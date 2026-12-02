--[[
    BEE SWARM SIMULATOR
    SPROUT FINDER + HIVE CLAIMING + AUTO SERVER HOPPER
    Delta Android

    Fix41: adaptive character navigation, live waypoint learning, resilient sprout
           detection, persistent farming lifecycle diagnostics, and safer memory handling.
]]

--==================================================
-- LOG MIRROR
--==================================================
local sfLogLines, sfLogLimit = {}, 200
local sfLogListeners = {}
local originalWarn, originalPrint = warn, print

local function sflog(level, ...)
    local parts = {}
    for i = 1, select("#", ...) do parts[i] = tostring(select(i, ...)) end
    local line = "[" .. level .. "] " .. table.concat(parts, " ")
    line = line:gsub("\r", ""):gsub("\n", " | ")
    table.insert(sfLogLines, line)
    while #sfLogLines > sfLogLimit do table.remove(sfLogLines, 1) end
    for _, fn in ipairs(sfLogListeners) do pcall(fn, line) end
    if level == "WARN" then originalWarn(...) else originalPrint(...) end
end
local function warn(...) sflog("WARN", ...) end
local function print(...) sflog("INFO", ...) end

--==================================================
-- SERVICES
--==================================================
local Players = game:GetService("Players")
local StarterGui = game:GetService("StarterGui")
local TeleportService = game:GetService("TeleportService")
local HttpService = game:GetService("HttpService")
local CoreGui = game:GetService("CoreGui")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local PathfindingService = game:GetService("PathfindingService")
local VirtualUser = game:GetService("VirtualUser")
local UserInputService = game:GetService("UserInputService")

local runEnv = _G
if type(getgenv) == "function" then
    local ok, env = pcall(getgenv)
    if ok and type(env) == "table" then runEnv = env end
end
runEnv.__SproutFinderRun = (runEnv.__SproutFinderRun or 0) + 1
local RUN_ID = runEnv.__SproutFinderRun
local function isCurrentRun() return runEnv.__SproutFinderRun == RUN_ID end

local Player = Players.LocalPlayer
local PlaceId = game.PlaceId
local SproutFolder = workspace:WaitForChild("Sprouts")
local Honeycombs = workspace:WaitForChild("Honeycombs")
local ClaimHiveRemote = ReplicatedStorage:WaitForChild("Events"):WaitForChild("ClaimHive")

--==================================================
-- SETTINGS
--==================================================
local REFRESH_RATE = 0.5
local AUTO_HOP_DELAY = 5
local POST_SPROUT_LOOT_TIME = 30
local HIVE_RETRY_DELAY = 5
local HIVE_CONFIRM_TIMEOUT = 6
local MOVEMENT_UPDATE_RATE = 0.25
local PATH_RETRY_DELAY = 1.5
local TARGET_REACHED_DISTANCE = 10
local WAYPOINT_REACHED_DISTANCE = 4
local TARGET_REPATH_DISTANCE = 6
local AGENT_RADIUS, AGENT_HEIGHT = 2, 5
local AGENT_CAN_JUMP, AGENT_JUMP_HEIGHT, AGENT_MAX_SLOPE = true, 8, 45
local ESP_COLOR = Color3.fromRGB(80, 255, 120)
local SETTINGS_DIR = "SproutFinder/Settings"
local SETTINGS_FILE = SETTINGS_DIR .. "/Settings.json"
local LEGACY_SETTINGS_FILE = "SproutFinder_FieldSettings.json"
local SCRIPT_VERSION = "Fix41"
-- Fix41 keeps Fix40 compatibility while making the movement profile adaptive.
local SHOW_PATH_VISUAL = true
local SCRIPT_URL = ""

local sproutTypes = {
    "Sprout","Rare Sprout","Epic Sprout","Legendary Sprout",
    "Supreme Sprout","Moon Sprout","Gummy Sprout"
}
local priorityOrder = {
    "Gummy Sprout","Moon Sprout","Supreme Sprout",
    "Legendary Sprout","Epic Sprout","Rare Sprout","Sprout"
}

--==================================================
-- VARIABLES
--==================================================
local Tracked = {}
local hopping, autoHoppingEnabled = false, true
local noSproutSince, previouslyFound, lootGraceActive = os.clock(), false, false
local selectedFields, allFieldsSelected = {}, true
local availableFields, fieldZones, selectedTypes, allTypesSelected = {}, {}, {}, true
local hiveClaimed, hiveClaiming, currentHive = false, false, nil
local hiveStatus = "Checking hive ownership..."
local currentTarget, pursuitTarget, pathVizFolder = nil, nil, nil
local movementEnabled, movementStatus, movementGeneration = true, "Waiting for hive", 0
local JUMP_RETRY_INTERVAL, JUMP_TRIGGER_DISTANCE = 0.25, 6
local JUMP_CONFIRM_TIMEOUT = 0.55
local JUMP_MAX_HOLD_TIME = 2.5
local JUMP_MAX_ATTEMPTS = 3
local JUMP_LANDING_RADIUS, JUMP_LANDING_VERTICAL = 5, 3.5
local JUMP_MIN_PROGRESS = 1
local STEER_JUMP_HEIGHT = 3.5
-- Fix22: last-mile direct approach + field routing
local DIRECT_APPROACH_RANGE    = 30    -- max horizontal studs for direct MoveTo
local DIRECT_APPROACH_HEIGHT   = 12    -- max vertical diff we'll try to reach
local DIRECT_APPROACH_TIMEOUT  = 3.0   -- seconds before giving up
local DIRECT_ARRIVE_RADIUS     = 3     -- horizontal studs to consider "at sprout"
local DIRECT_ARRIVE_VERTICAL   = 2.5   -- vertical studs to consider "at sprout"
local ELEVATED_THRESHOLD       = 5     -- sprout is "elevated" if this far above ground

--==================================================
-- NAVIGATION MODULE REGISTRY (Fix33 foundation)
--==================================================
-- Keep this script self-contained for Delta. New navigation systems are
-- attached to these namespaces instead of adding many top-level locals.
local Navigation = {
    Character = {},
    Sensor = {},
    Spatial = {},
    Transitions = {},
    Native = {},
    Voxel = {},
    Movement = {},
    Recovery = {},
    Performance = {},
    State = {generation = 0, activeTarget = nil, lastResult = nil, attempt = 0},
    Stats = {navigationAttempts=0, navigationFailures=0, navigationSuccesses=0,
        sproutsBroken=0, collectionAttempts=0, collectionSuccesses=0, serverHops=0,
        completedCycles=0,byField={},bySprout={},instanceIds=setmetatable({}, {__mode="k"}),nextInstanceId=0},
    Farming = {state="SEARCHING", target=nil, reachedAt=0, lootStartedAt=0,
        collectionVerified=false, lastStatus="Waiting for a sprout"},
    Recovery = {LiveFailures={}, liveFailureLimit=256, liveFailureTTL=120},
}

-- Shared result contract for native and future custom planners. The legacy
-- multi-return planner is adapted here so its behavior can be preserved.
function Navigation.Stats.sproutKey(target)
    if not target then return "Unknown_Sprout" end
    local name, position = "Sprout", nil
    pcall(function() name=target.Name; position=target.Position end)
    if typeof(position) == "Vector3" then
        -- Position-cell identity survives script restarts, unlike an Instance
        -- counter. Bee Swarm sprouts are normally stationary during their life.
        return string.format("%s@%d:%d:%d", tostring(name),
            math.floor(position.X/8+0.5), math.floor(position.Y/5+0.5),
            math.floor(position.Z/8+0.5))
    end
    return tostring(name) .. "@Unknown_Position"
end
function Navigation.Stats.increment(bucket,key,counter)
    if type(key)~="string" or key=="" then key="Unknown" end
    local group=Navigation.Stats[bucket]
    if type(group)~="table" then group={}; Navigation.Stats[bucket]=group end
    group[key]=group[key] or {}
    group[key][counter]=(group[key][counter] or 0)+1
    Navigation.Stats.dirty = true
end
function Navigation.Stats.markDirty()
    Navigation.Stats.dirty = true
end

Navigation.Result = {}
function Navigation.Result.fromLegacy(path, waypoints, reason, goal, tried, routeType)
    local success = path ~= nil and type(waypoints) == "table" and #waypoints >= 2
    local normalizedReason = nil
    if not success then normalizedReason = reason end
    return {
        status = success and "Success" or "Failed",
        planner = "Native",
        path = path,
        waypoints = waypoints,
        reason = normalizedReason,
        destination = goal,
        tried = tried,
        routeType = routeType,
        searchId = Navigation.State.generation,
    }
end

--==================================================
-- NOTIFICATIONS / EXECUTOR FILE FUNCTIONS
--==================================================
local function notify(message)
    pcall(function()
        StarterGui:SetCore("SendNotification", {
            Title = "Sprout Finder", Text = tostring(message), Duration = 5
        })
    end)
end

local function getExecutorFunction(name)
    local env
    if type(getgenv) == "function" then pcall(function() env = getgenv() end) end
    if env and type(env[name]) == "function" then return env[name] end
    if type(_G[name]) == "function" then return _G[name] end
    return nil
end

local idledConnection = Player.Idled:Connect(function()
    pcall(function()
        VirtualUser:CaptureController()
        VirtualUser:ClickButton2(Vector2.new())
    end)
end)

local queueOnTeleportFunction = getExecutorFunction("queue_on_teleport")
    or getExecutorFunction("queueonteleport")
    or (type(queue_on_teleport) == "function" and queue_on_teleport) or nil
local reloadWarned = false

local function queueReload()
    if SCRIPT_URL == "" then
        if not reloadWarned then
            reloadWarned = true
            notify("Auto-reload is off. Set SCRIPT_URL, or use Delta's auto-execute.")
        end
        return
    end
    if not queueOnTeleportFunction then
        if not reloadWarned then
            reloadWarned = true
            notify("queue_on_teleport isn't available in this executor.")
        end
        return
    end
    pcall(function()
        queueOnTeleportFunction(string.format(
            'loadstring(game:HttpGet("%s?v=" .. os.time()))()', SCRIPT_URL))
    end)
end

local isfileFunction = getExecutorFunction("isfile")
local readfileFunction = getExecutorFunction("readfile")
local writefileFunction = getExecutorFunction("writefile")
local makefolderFunction = getExecutorFunction("makefolder")
local isfolderFunction = getExecutorFunction("isfolder")

-- Delta executor files are relative to its workspace. Keep settings at their
-- legacy location, but isolate the two navigation-learning databases.
local SF_ROOT = "SproutFinder"
local FAILED_MEMORY_DIR = SF_ROOT .. "/Failed_Stuck_Memory"
local SUCCESS_MEMORY_DIR = SF_ROOT .. "/Successful_Pathfinding"
local function ensureFolder(path)
    local exists = false
    if type(isfolderFunction) == "function" then
        local checkOK = pcall(function() exists = isfolderFunction(path) == true end)
        if checkOK and exists then return true end
    end
    if type(makefolderFunction) ~= "function" then
        return false, "makefolder unavailable and folder could not be verified"
    end
    local ok, err = pcall(function() makefolderFunction(path) end)
    if ok and type(isfolderFunction) == "function" then
        local created = false
        local verifyOK = pcall(function() created = isfolderFunction(path) == true end)
        if not verifyOK or not created then return false, "folder creation could not be verified: " .. path end
    end
    if not ok then
        -- Some executors throw when a folder already exists; verify before failing.
        if type(isfolderFunction) == "function" then
            local nowExists = false
            pcall(function() nowExists = isfolderFunction(path) == true end)
            if nowExists then return true end
        end
        return false, tostring(err)
    end
    return true
end
local function fieldFileToken(name)
    local token = tostring(name or "Unknown_Field"):gsub("[^%w%-_]", "_")
    if token == "" then token = "Unknown_Field" end
    return token
end
local function ensureMemoryFolders()
    local rootOK, rootErr = ensureFolder(SF_ROOT)
    if not rootOK then return false, rootErr end
    local failedOK, failedErr = ensureFolder(FAILED_MEMORY_DIR)
    if not failedOK then return false, failedErr end
    local successOK, successErr = ensureFolder(SUCCESS_MEMORY_DIR)
    if not successOK then return false, successErr end
    local settingsOK, settingsErr = ensureFolder(SETTINGS_DIR)
    if not settingsOK then return false, settingsErr end
    return true
end

-- Farming/navigation counters persist independently of the two route databases.
-- Per-sprout keys are session identities; field and global totals are durable.
Navigation.Stats.fileName = SETTINGS_DIR .. "/FarmingStats_" .. tostring(PlaceId) .. ".json"
Navigation.Stats.loadStatus = "Not loaded"
Navigation.Stats.saveStatus = "Not saved"
Navigation.Stats.saveScheduled = false
function Navigation.Stats.load()
    if type(isfileFunction) ~= "function" or type(readfileFunction) ~= "function" then
        Navigation.Stats.loadStatus = "Filesystem read API unavailable"
        return false
    end
    local function readCandidate(file)
        local exists = false
        local checkOK = pcall(function() exists = isfileFunction(file) == true end)
        if not checkOK or not exists then return nil, "Missing" end
        local ok, data = pcall(function() return HttpService:JSONDecode(readfileFunction(file)) end)
        if not ok or type(data) ~= "table" or data.version ~= 1 or data.placeId ~= PlaceId
            or type(data.totals) ~= "table" then return nil, "Invalid counter file" end
        return data
    end
    local data, why = readCandidate(Navigation.Stats.fileName)
    if not data then
        local backup, backupWhy = readCandidate(Navigation.Stats.fileName .. ".bak")
        if backup then
            data = backup
            Navigation.Stats.loadStatus = "Recovered backup"
            warn("[Farming Stats] Primary counter file unavailable; recovered backup")
        else
            if why ~= "Missing" or backupWhy ~= "Missing" then
                Navigation.Stats.loadStatus = "Load failed; original files preserved"
                warn("[Farming Stats] Counter file could not be decoded; preserving both primary and backup")
                return false
            end
            Navigation.Stats.loadStatus = "No saved counters"
            return false
        end
    else
        Navigation.Stats.loadStatus = "Loaded primary"
    end
    local function safeCount(v)
        v = tonumber(v)
        if not v or v ~= v or v < 0 or v == math.huge then return 0 end
        return math.clamp(math.floor(v), 0, 2147483647)
    end
    local totals = data.totals
    for _, key in ipairs({"navigationAttempts","navigationFailures","navigationSuccesses","sproutsBroken",
        "collectionAttempts","collectionSuccesses","serverHops","completedCycles"}) do
        Navigation.Stats[key] = safeCount(totals[key])
    end
    for _, bucketName in ipairs({"byField","bySprout"}) do
        local source = type(data[bucketName]) == "table" and data[bucketName] or {}
        local destination = Navigation.Stats[bucketName]
        for key, counters in pairs(source) do
            if type(key) == "string" and type(counters) == "table" then
                local clean = {}
                for counter, value in pairs(counters) do
                    if type(counter) == "string" then clean[counter] = safeCount(value) end
                end
                destination[key] = clean
            end
        end
    end
    Navigation.Stats.dirty = false
    return true
end
function Navigation.Stats.flush()
    if not Navigation.Stats.dirty then return false end
    if type(writefileFunction) ~= "function" then
        Navigation.Stats.saveStatus = "Filesystem write API unavailable"
        return false
    end
    local folderOK, folderErr = ensureFolder(SETTINGS_DIR)
    if not folderOK then Navigation.Stats.saveStatus = "Settings folder unavailable: " .. tostring(folderErr); return false end
    local totals = {}
    for _, key in ipairs({"navigationAttempts","navigationFailures","navigationSuccesses","sproutsBroken",
        "collectionAttempts","collectionSuccesses","serverHops","completedCycles"}) do
        totals[key] = math.max(0, math.floor(tonumber(Navigation.Stats[key]) or 0))
    end
    local function cleanBucket(source)
        local out = {}
        for key, counters in pairs(source or {}) do
            if type(key) == "string" and type(counters) == "table" then
                out[key] = {}
                for counter, value in pairs(counters) do
                    if type(counter) == "string" then out[key][counter] = math.max(0, math.floor(tonumber(value) or 0)) end
                end
            end
        end
        return out
    end
    local okEncode, encoded = pcall(function()
        return HttpService:JSONEncode({version=1,placeId=PlaceId,savedAt=os.time(),totals=totals,
            byField=cleanBucket(Navigation.Stats.byField),bySprout=cleanBucket(Navigation.Stats.bySprout)})
    end)
    if not okEncode then Navigation.Stats.saveStatus = "Encoding failed"; return false end
    local temp = Navigation.Stats.fileName .. ".tmp"
    local okWrite, err = pcall(function() writefileFunction(temp, encoded) end)
    if not okWrite then Navigation.Stats.saveStatus = "Temporary write failed: " .. tostring(err); return false end
    if type(readfileFunction) == "function" then
        local verifyOK, verify = pcall(function() return readfileFunction(temp) end)
        if not verifyOK or verify ~= encoded then Navigation.Stats.saveStatus = "Temporary read-back failed"; return false end
    end
    if type(isfileFunction) == "function" and type(readfileFunction) == "function" then
        local exists, old = false, nil
        pcall(function() exists = isfileFunction(Navigation.Stats.fileName) == true end)
        if exists then pcall(function() old = readfileFunction(Navigation.Stats.fileName) end) end
        if type(old) == "string" then
            local validOld = false
            pcall(function() local d=HttpService:JSONDecode(old); validOld=type(d)=="table" and d.version==1 and d.placeId==PlaceId end)
            if validOld then pcall(function() writefileFunction(Navigation.Stats.fileName .. ".bak", old) end) end
        end
    end
    local okPrimary, primaryErr = pcall(function() writefileFunction(Navigation.Stats.fileName, encoded) end)
    if okPrimary and type(readfileFunction) == "function" then
        local verifyOK, verify = pcall(function() return readfileFunction(Navigation.Stats.fileName) end)
        okPrimary = verifyOK and verify == encoded
        if not okPrimary then primaryErr = "Primary read-back mismatch" end
    end
    if not okPrimary then Navigation.Stats.saveStatus = "Primary write failed: " .. tostring(primaryErr); return false end
    Navigation.Stats.dirty = false
    Navigation.Stats.saveStatus = "Saved and verified"
    return true
end
function Navigation.Stats.scheduleSave()
    Navigation.Stats.dirty = true
    if Navigation.Stats.saveScheduled then return end
    Navigation.Stats.saveScheduled = true
    task.delay(8, function()
        Navigation.Stats.saveScheduled = false
        if isCurrentRun() and Navigation.Stats.dirty then Navigation.Stats.flush() end
    end)
end
Navigation.Stats.load()

--==================================================
-- FIELD EXCLUSIONS
--==================================================
local excludedFields = {
    bluebrickfield=true, hubfield=true, mixedbrickfield=true,
    redbrickfield=true, whitebrickfield=true, antfield=true
}
local function normalizeFieldName(n) return string.lower(n):gsub("[%s_%-]", "") end
local function isExcludedField(n) return excludedFields[normalizeFieldName(n)] == true end

--==================================================
-- PERSISTENT SETTINGS
--==================================================
local function saveSettings()
    if not writefileFunction then return false end
    local rootOK, rootErr = ensureFolder(SF_ROOT)
    if not rootOK then warn("[Sprout Finder] Settings root unavailable:", rootErr); return false end
    local folderOK, folderErr = ensureFolder(SETTINGS_DIR)
    if not folderOK then warn("[Sprout Finder] Settings folder unavailable:", folderErr); return false end
    local sf, st = {}, {}
    for n, s in pairs(selectedFields) do
        if s and not isExcludedField(n) then table.insert(sf, n) end
    end
    for n, s in pairs(selectedTypes) do if s then table.insert(st, n) end end
    local settings = {
        version = 4,
        allFieldsSelected = allFieldsSelected, selectedFields = sf,
        allTypesSelected = allTypesSelected, selectedTypes = st,
        priorityOrder = priorityOrder
    }
    local ok, err = pcall(function()
        writefileFunction(SETTINGS_FILE, HttpService:JSONEncode(settings))
    end)
    if not ok then warn("[Sprout Finder] Save failed:", err) end
    return ok
end

local function loadSettings()
    if not isfileFunction or not readfileFunction then return end
    local sourceFile = SETTINGS_FILE
    local exists = false
    pcall(function() exists = isfileFunction(sourceFile) == true end)
    if not exists then
        sourceFile = LEGACY_SETTINGS_FILE
        pcall(function() exists = isfileFunction(sourceFile) == true end)
    end
    if not exists then return end
    local ok, settings = pcall(function()
        return HttpService:JSONDecode(readfileFunction(sourceFile))
    end)
    if not ok or type(settings) ~= "table" then
        notify("Saved settings could not be loaded.")
        return
    end
    allFieldsSelected = settings.allFieldsSelected ~= false
    allTypesSelected = settings.allTypesSelected ~= false
    table.clear(selectedFields); table.clear(selectedTypes)
    if type(settings.selectedFields) == "table" then
        for _, n in ipairs(settings.selectedFields) do
            if type(n) == "string" and not isExcludedField(n) then selectedFields[n] = true end
        end
    end
    if type(settings.selectedTypes) == "table" then
        for _, n in ipairs(settings.selectedTypes) do
            for _, v in ipairs(sproutTypes) do
                if n == v then selectedTypes[n] = true end
            end
        end
    end
    if type(settings.priorityOrder) == "table" then
        local r, seen = {}, {}
        for _, n in ipairs(settings.priorityOrder) do
            for _, v in ipairs(sproutTypes) do
                if n == v and not seen[n] then table.insert(r, n); seen[n] = true end
            end
        end
        for _, n in ipairs(sproutTypes) do
            if not seen[n] then table.insert(r, n) end
        end
        priorityOrder = r
    end
    notify("Previous settings restored.")
end
loadSettings()

--==================================================
-- HIVE CLAIMING
--==================================================
local function getHiveOwner(h)
    local o = h and h:FindFirstChild("Owner")
    if o and o:IsA("ObjectValue") then return o.Value end
    return nil
end
local function getHiveID(h)
    local i = h and h:FindFirstChild("HiveID")
    if i and (i:IsA("IntValue") or i:IsA("NumberValue")) then return i.Value end
    return nil
end
local function findOwnedHive()
    for _, h in ipairs(Honeycombs:GetChildren()) do
        if getHiveOwner(h) == Player then return h end
    end
    return nil
end
local function findAvailableHive()
    for _, h in ipairs(Honeycombs:GetChildren()) do
        local o = h:FindFirstChild("Owner")
        local id = getHiveID(h)
        if o and o:IsA("ObjectValue") and o.Value == nil and type(id) == "number" then
            return h, id
        end
    end
    return nil, nil
end
local function updateHiveOwnership()
    local owned = findOwnedHive()
    if owned then
        currentHive, hiveClaimed = owned, true
        hiveStatus = "Hive claimed: " .. owned.Name
        return true
    end
    currentHive, hiveClaimed = nil, false
    return false
end
local function claimHive(hive, hiveID)
    if not hive or hiveID == nil then return false end
    if getHiveOwner(hive) ~= nil then return getHiveOwner(hive) == Player end
    hiveStatus = "Claiming " .. hive.Name .. "..."
    notify("Attempting to claim " .. hive.Name .. "...")
    local ok, err = pcall(function() ClaimHiveRemote:FireServer(hiveID) end)
    if not ok then
        warn("[Hive Claim] Remote request failed:", err)
        hiveStatus = "Claim request failed"
        return false
    end
    local started = os.clock()
    while os.clock() - started < HIVE_CONFIRM_TIMEOUT do
        if getHiveOwner(hive) == Player then
            currentHive, hiveClaimed = hive, true
            hiveStatus = "Hive claimed: " .. hive.Name
            notify("Successfully claimed " .. hive.Name .. "!")
            return true
        end
        local owned = findOwnedHive()
        if owned then
            currentHive, hiveClaimed = owned, true
            hiveStatus = "Hive claimed: " .. owned.Name
            notify("Hive ownership confirmed!")
            return true
        end
        task.wait(0.25)
    end
    hiveStatus = "Claim not confirmed"
    return false
end

task.spawn(function()
    while isCurrentRun() do
        if updateHiveOwnership() then
            task.wait(2)
        else
            hiveClaiming = true
            local h, id = findAvailableHive()
            if h and id then
                hiveStatus = "Available hive found: " .. h.Name
                claimHive(h, id)
            else
                hiveStatus = "All hives occupied - waiting"
                task.wait(HIVE_RETRY_DELAY)
            end
            hiveClaiming = false
            if not hiveClaimed then task.wait(HIVE_RETRY_DELAY) end
        end
    end
end)

--==================================================
-- FIELD ZONE DETECTION
--==================================================
local function getZoneBounds(zone)
    if zone:IsA("BasePart") then return zone.CFrame, zone.Size end
    if zone:IsA("Model") then
        local ok, cf, size = pcall(function() return zone:GetBoundingBox() end)
        if ok then return cf, size end
    end
    local minX,minY,minZ = math.huge,math.huge,math.huge
    local maxX,maxY,maxZ = -math.huge,-math.huge,-math.huge
    local found = false
    for _, p in ipairs(zone:GetDescendants()) do
        if p:IsA("BasePart") then
            found = true
            local h, pos = p.Size/2, p.Position
            minX = math.min(minX, pos.X-h.X); minY = math.min(minY, pos.Y-h.Y); minZ = math.min(minZ, pos.Z-h.Z)
            maxX = math.max(maxX, pos.X+h.X); maxY = math.max(maxY, pos.Y+h.Y); maxZ = math.max(maxZ, pos.Z+h.Z)
        end
    end
    if not found then return nil, nil end
    local c = Vector3.new((minX+maxX)/2,(minY+maxY)/2,(minZ+maxZ)/2)
    local s = Vector3.new(maxX-minX, maxY-minY, maxZ-minZ)
    return CFrame.new(c), s
end

local function loadFieldZones()
    table.clear(availableFields); table.clear(fieldZones)
    local folder = workspace:FindFirstChild("FlowerZones") or workspace:WaitForChild("FlowerZones", 15)
    if not folder then notify("FlowerZones folder not found!") return end
    for _, zone in ipairs(folder:GetChildren()) do
        if not isExcludedField(zone.Name) then
            local cf, size = getZoneBounds(zone)
            if cf and size then
                table.insert(availableFields, zone.Name)
                table.insert(fieldZones, {name=zone.Name, cf=cf, size=size})
            end
        end
    end
    table.sort(availableFields)
    notify("Loaded " .. #availableFields .. " fields.")
end

local function getSproutField(pos)
    local best, smallest = nil, math.huge
    for _, z in ipairs(fieldZones) do
        local p = z.cf:PointToObjectSpace(pos)
        local s = z.size
        if math.abs(p.X) <= s.X/2+1 and math.abs(p.Y) <= s.Y/2+5 and math.abs(p.Z) <= s.Z/2+1 then
            local vol = s.X*s.Y*s.Z
            if vol < smallest then smallest, best = vol, z.name end
        end
    end
    return best or "Unknown"
end
local function getMemoryField(pos)
    local field=getSproutField(pos)
    return field == "Unknown" and "Unknown_Field" or field
end
loadFieldZones()
local function isFieldSelected(n) return allFieldsSelected or selectedFields[n] == true end

-- Fix22: return the field zone object for a sprout
local function getFieldZoneForSprout(sprout)
    local name = getSproutField(sprout.Position)
    for _, z in ipairs(fieldZones) do
        if z.name == name then return z end
    end
    return nil
end

--==================================================
-- SPROUT DETECTION
--==================================================
local function isSprout(o)
    if not o or not o:IsA("BasePart") then return false end
    local growth = o:FindFirstChild("GrowthStep")
    if not growth then return false end
    -- GrowthStep is a replicated value object in the live Sprout instance.
    -- Do not depend on its Value being available during the first replication frame.
    return growth:IsA("ValueBase")
end
local function getBillboardText(s)
    local gp = s:FindFirstChild("GuiPos"); local g = gp and gp:FindFirstChild("Gui")
    local f = g and g:FindFirstChild("Frame"); local l = f and f:FindFirstChild("TextLabel")
    return l and l.Text or "Unknown"
end
local function getGrowth(s)
    local g = s:FindFirstChild("GrowthStep")
    return g and tostring(g.Value) or "Unknown"
end
local function getSproutType(s)
    local hue, sat, val = s.Color:ToHSV()
    local mat, trans = s.Material, s.Transparency
    local light = s:FindFirstChild("PointLight")
    local glow = mat == Enum.Material.Neon or (light and light:IsA("PointLight") and light.Enabled)
    if (hue >= 0.88 or hue <= 0.04) and (trans > 0.05 or mat == Enum.Material.Glass) then return "Gummy Sprout" end
    if sat <= 0.13 and val >= 0.45 and val <= 0.9 then return "Rare Sprout" end
    if hue >= 0.075 and hue <= 0.17 and sat >= 0.3 then return "Epic Sprout" end
    if hue >= 0.38 and hue <= 0.52 and sat >= 0.2 then return "Legendary Sprout" end
    if hue >= 0.52 and hue <= 0.69 and sat >= 0.2 and glow then return "Moon Sprout" end
    if hue >= 0.18 and hue <= 0.39 and sat >= 0.2 then return glow and "Supreme Sprout" or "Sprout" end
    return "Unknown"
end
local function isTypeSelected(n) return allTypesSelected or selectedTypes[n] == true end

--==================================================
-- CHARACTER HELPERS
--==================================================
local function getCharacter() return Player.Character end
local function getHumanoid()
    local c = getCharacter(); return c and c:FindFirstChildOfClass("Humanoid")
end
local function getRoot()
    local c = getCharacter(); return c and c:FindFirstChild("HumanoidRootPart")
end
local function resetCharacter()
    local h = getHumanoid()
    if h and h.Health > 0 then
        notify("Looting finished! Resetting character...")
        pcall(function() h.Health = 0 end)
        task.wait(1)
    end
end

--==================================================
-- CAMERA MANAGEMENT
--==================================================
local function resetCamera()
    pcall(function()
        Player.CameraMode = Enum.CameraMode.Classic
        Player.CameraMaxZoomDistance = 128
        Player.CameraMinZoomDistance = 0.5
    end)
    pcall(function()
        local cam = workspace.CurrentCamera
        if cam then cam.CameraType = Enum.CameraType.Custom end
    end)
    pcall(function()
        local hum = getHumanoid()
        if hum then hum.CameraOffset = Vector3.zero end
    end)
end

local function getCameraDiagnostic()
    local cam = workspace.CurrentCamera
    local root = getRoot()
    local mode = "?"
    pcall(function() mode = tostring(Player.CameraMode):gsub("Enum%.CameraMode%.", "") end)
    local zoom = Player.CameraMaxZoomDistance
    local ctype = cam and tostring(cam.CameraType):gsub("Enum%.CameraType%.", "") or "nil"
    local subject = "nil"
    if cam and cam.CameraSubject then
        subject = cam.CameraSubject:IsA("Humanoid") and "Humanoid" or cam.CameraSubject.Name
    end
    local offset = "?"
    local hum = getHumanoid()
    if hum then
        local o = hum.CameraOffset
        offset = string.format("(%.1f,%.1f,%.1f)", o.X, o.Y, o.Z)
    end
    local camDist = -1
    if cam and root then
        camDist = (cam.CFrame.Position - root.Position).Magnitude
    end
    return string.format(
        "camera: mode=%s type=%s zoomMax=%.1f subject=%s offset=%s camDist=%.1f",
        mode, ctype, zoom, subject, offset, camDist)
end

--==================================================
-- TARGET SELECTION
--==================================================
local function getEligibleSprouts()
    local r = {}
    for _, o in ipairs(SproutFolder:GetChildren()) do
        if isSprout(o) then
            local f, t = getSproutField(o.Position), getSproutType(o)
            if isFieldSelected(f) and isTypeSelected(t) then
                table.insert(r, {instance=o, field=f, type=t, position=o.Position})
            end
        end
    end
    return r
end
local function getPriorityIndex(t)
    for i, n in ipairs(priorityOrder) do if n == t then return i end end
    return math.huge
end
local function chooseTarget()
    Navigation.Farming.reconcileTarget()
    if Navigation.Farming.state == "COLLECTING" then return nil end
    if not updateHiveOwnership() then return nil end
    -- Keep the target lock through brief character/respawn gaps. A valid selected
    -- target remains the pursuit target even if another higher-priority sprout appears.
    if pursuitTarget and pursuitTarget.Parent == SproutFolder and isSprout(pursuitTarget) then
        local pf, pt = getSproutField(pursuitTarget.Position), getSproutType(pursuitTarget)
        if isFieldSelected(pf) and isTypeSelected(pt) then
            return {instance=pursuitTarget, field=pf, type=pt, position=pursuitTarget.Position}
        end
    end
    pursuitTarget = nil
    local root = getRoot(); if not root then return nil end
    local best, bp, bd, cur = nil, math.huge, math.huge, nil
    for _, c in ipairs(getEligibleSprouts()) do
        local p = getPriorityIndex(c.type)
        local d = (c.position - root.Position).Magnitude
        if c.instance == currentTarget then cur = c end
        if p < bp or (p == bp and d < bd) then best, bp, bd = c, p, d end
    end
    if cur then return cur end
    return best
end

--==================================================
-- ESP
--==================================================
local function removeESP(s)
    local d = Tracked[s]; if not d then return end
    if d.highlight then d.highlight:Destroy() end
    if d.billboard then d.billboard:Destroy() end
    Tracked[s] = nil
end
local function createESP(s, field, type_)
    if not isSprout(s) then return end
    local old = Tracked[s]
    if old and old.highlight and old.highlight.Parent and old.billboard and old.billboard.Parent
        and old.label and old.label.Parent then
        old.field, old.type = field, type_
        return
    end
    if old then removeESP(s) end
    local h, b
    local ok, result = pcall(function()
        h = Instance.new("Highlight")
        h.Adornee = s; h.FillColor = ESP_COLOR; h.OutlineColor = Color3.new(1,1,1)
        h.FillTransparency = 0.65; h.DepthMode = Enum.HighlightDepthMode.AlwaysOnTop
        h.Parent = s
        b = Instance.new("BillboardGui")
        b.Adornee = s; b.Size = UDim2.fromOffset(250, 105)
        b.StudsOffset = Vector3.new(0, 4, 0); b.AlwaysOnTop = true; b.Parent = s
        local l = Instance.new("TextLabel")
        l.Size = UDim2.fromScale(1, 1); l.BackgroundTransparency = 0.2
        l.BackgroundColor3 = Color3.fromRGB(15,20,15); l.TextColor3 = Color3.new(1,1,1)
        l.TextStrokeTransparency = 0; l.TextScaled = true; l.Font = Enum.Font.GothamBold
        l.Parent = b
        Tracked[s] = {highlight=h, billboard=b, label=l, field=field, type=type_}
    end)
    if not ok then
        pcall(function() if h then h:Destroy() end end)
        pcall(function() if b then b:Destroy() end end)
        Tracked[s] = nil
        warn("[Sprout Finder] ESP creation will retry on next scan:", result)
    end
end
local function updateESP(s, d)
    if not s.Parent then removeESP(s); return end
    local root = getRoot()
    local dist = root and (s.Position - root.Position).Magnitude or 0
    d.label.Text = d.type .. "\n" .. getBillboardText(s) ..
        " | Growth: " .. getGrowth(s) .. "\nField: " .. d.field ..
        "\nDistance: " .. string.format("%.1f", dist) .. " studs"
end
local function scan()
    local found = false
    for _, o in ipairs(SproutFolder:GetChildren()) do
        if isSprout(o) then
            local f, t = getSproutField(o.Position), getSproutType(o)
            local m = isFieldSelected(f) and isTypeSelected(t)
            if m then
                found = true
                local d = Tracked[o]
                if not d or not d.highlight or not d.highlight.Parent
                    or not d.billboard or not d.billboard.Parent or not d.label or not d.label.Parent then
                    createESP(o, f, t)
                    d = Tracked[o]
                end
                if d then
                    d.field, d.type = f, t
                    pcall(updateESP, o, d)
                end
            else removeESP(o) end
        end
    end
    for s in pairs(Tracked) do
        if not s.Parent or not isSprout(s) then removeESP(s) end
    end
    return found
end

-- Event-driven discovery complements the periodic reconciliation scan. A sprout
-- may replicate before GrowthStep; the child event schedules a fresh recognition pass.
local sproutScanQueued = false
local function queueSproutReconcile()
    if sproutScanQueued then return end
    sproutScanQueued = true
    task.defer(function()
        sproutScanQueued = false
        if isCurrentRun() then pcall(scan) end
    end)
end
SproutFolder.ChildAdded:Connect(function(child)
    queueSproutReconcile()
    child.ChildAdded:Connect(function(descendant)
        if descendant.Name == "GrowthStep" then queueSproutReconcile() end
    end)
end)
SproutFolder.DescendantAdded:Connect(function(descendant)
    if descendant.Name == "GrowthStep" then queueSproutReconcile() end
end)

--==================================================
-- ROUTE VISUALISATION
--==================================================
local VIZ_PATH = Color3.fromRGB(0,255,100)
local VIZ_JUMP = Color3.fromRGB(255,220,0)
local VIZ_GOAL = Color3.fromRGB(255,255,255)

local function getPathVizFolder()
    if pathVizFolder and pathVizFolder.Parent then return pathVizFolder end
    local old = workspace:FindFirstChild("SproutFinderPathViz")
    if old then old:Destroy() end
    pathVizFolder = Instance.new("Folder")
    pathVizFolder.Name = "SproutFinderPathViz"
    pathVizFolder.Parent = workspace
    return pathVizFolder
end
local function clearPathViz()
    if pathVizFolder then pcall(function() pathVizFolder:ClearAllChildren() end) end
end
local function vizPart(size, cf, col, shape)
    local p = Instance.new("Part")
    p.Anchored = true; p.CanCollide = false; p.CanTouch = false; p.CanQuery = false
    p.CastShadow = false; p.Material = Enum.Material.Neon
    p.Color = col; p.Size = size
    if shape then p.Shape = shape end
    p.CFrame = cf; p.Parent = getPathVizFolder()
    return p
end
local function drawLine(a, b, c)
    local d = b - a; local l = d.Magnitude
    if l < 0.2 then return end
    vizPart(Vector3.new(0.3,0.3,l), CFrame.lookAt(a + d/2, b), c)
end
local function drawDot(pos, c, s)
    vizPart(Vector3.new(s,s,s), CFrame.new(pos), c, Enum.PartType.Ball)
end
local function drawRoute(route, col)
    if not SHOW_PATH_VISUAL then return end
    pcall(function()
        clearPathViz()
        local lift = Vector3.new(0, 0.6, 0)
        for i = 1, #route do
            local pos = route[i].Position + lift
            if i > 1 then drawLine(route[i-1].Position + lift, pos, col) end
            local isJump = route[i].Action == Enum.PathWaypointAction.Jump
            drawDot(pos, isJump and VIZ_JUMP or col, isJump and 1.2 or 0.8)
        end
        local last = route[#route]
        if last then drawDot(last.Position + lift, VIZ_GOAL, 1.6) end
    end)
end
local function stopMovement()
    clearPathViz(); movementGeneration += 1
    currentTarget, pursuitTarget, movementStatus = nil, nil, "Idle"
    if Navigation.Farming.state == "NAVIGATING" then Navigation.Farming.state = "SEARCHING" end
    local h, r = getHumanoid(), getRoot()
    if h and r then pcall(function() h:MoveTo(r.Position) end) end
end
local function targetIsValid(t) return t ~= nil and t.Parent == SproutFolder and isSprout(t) end

function Navigation.Farming.reconcileTarget()
    local farm=Navigation.Farming
    if farm.state == "BREAKING" and farm.target and not targetIsValid(farm.target) then
        Navigation.Stats.sproutsBroken += 1 -- observed disappearance after confirmed arrival
        Navigation.Stats.scheduleSave()
        Navigation.Stats.increment("byField",farm.targetField or "Unknown_Field","sproutsBroken")
        Navigation.Stats.increment("bySprout",farm.targetStatKey or "Unknown_Sprout","sproutsBroken")
        Navigation.Stats.collectionAttempts += 1
        Navigation.Stats.scheduleSave()
        Navigation.Stats.increment("byField",farm.targetField or "Unknown_Field","collectionAttempts")
        Navigation.Stats.increment("bySprout",farm.targetStatKey or "Unknown_Sprout","collectionAttempts")
        farm.state="COLLECTING"
        farm.lootStartedAt=os.clock()
        farm.collectionVerified=false
        farm.lastStatus="Reached sprout disappeared; allowing loot collection time"
    end
end

--==================================================
-- PATHFINDING
--==================================================
local DEBUG_PATHING, COMPUTE_TIMEOUT, PATH_BUDGET_SECONDS = true, 0.8, 5.0
local COMPUTE_BUSY_WAIT = 2.0 -- how long a new request waits for the one already running
local STRICT_AGENT = {
    AgentRadius=AGENT_RADIUS, AgentHeight=AGENT_HEIGHT,
    AgentCanJump=AGENT_CAN_JUMP, AgentJumpHeight=AGENT_JUMP_HEIGHT,
    AgentMaxSlope=AGENT_MAX_SLOPE, WaypointSpacing=10,
    Costs={Water=20}
}
local RELAXED_AGENT = {
    AgentRadius=1, AgentHeight=3, AgentCanJump=true,
    AgentJumpHeight=12, AgentMaxSlope=70, WaypointSpacing=6,
    Costs={Water=20}
}
local TINY_AGENT = {
    AgentRadius=0.5, AgentHeight=2, AgentCanJump=true,
    AgentJumpHeight=14, AgentMaxSlope=85, WaypointSpacing=4
}
-- Fix24: wider/taller margin, used after repeated stalls so routes keep away
-- from walls and tight gaps.
local WIDE_AGENT = {
    AgentRadius=3.5, AgentHeight=6, AgentCanJump=true,
    AgentJumpHeight=8, AgentMaxSlope=45, WaypointSpacing=8,
    Costs={Water=20}
}
-- Fix31 flags/state (helpers further down assign to these upvalues)
local USE_CLIENT_LINKS = true    -- experimental: client-side PathfindingLink for elevated Sprouts
local navLinkFolder = nil

-- Bee Swarm exposes character movement statistics in its player-facing UI in
-- some client builds. UI hierarchy is not a stable public API, so this reader is
-- deliberately optional: it accepts only exact stat-name matches and falls back
-- to the live Humanoid physics properties when no trustworthy value is present.
local function normalizeStatName(value)
    return tostring(value or ""):lower():gsub("[^%w]", "")
end
local function parseStatNumber(value)
    if type(value) == "number" then
        if value == value and value > 0 and value < 10000 then return value end
        return nil
    end
    if type(value) ~= "string" then return nil end
    local number = tonumber(value) or tonumber(value:match("[%+%-]?%d+%.?%d*"))
    if number and number == number and number > 0 and number < 10000 then return number end
    return nil
end
function Navigation.Movement.readBeeSwarmStats(force)
    local profile = Navigation.Movement.profile or {}
    local now = os.clock()
    if not force and profile.gameStatsScannedAt and now-profile.gameStatsScannedAt < 1.5 then
        return profile.gameStatSpeed, profile.gameStatJumpPower
    end
    profile.gameStatsScannedAt = now
    local speed, jump = nil, nil
    local speedNames = {movespeed=true, movementspeed=true}
    local jumpNames = {jumppower=true, jumpstrength=true}
    local roots = {}
    if Player then table.insert(roots, Player) end
    local character = getCharacter()
    if character then table.insert(roots, character) end
    local playerGui = Player and Player:FindFirstChildOfClass("PlayerGui")
    if playerGui then table.insert(roots, playerGui) end
    local function accept(name, value)
        local normalized = normalizeStatName(name)
        local n = parseStatNumber(value)
        if not n then return end
        if speedNames[normalized] and not speed then speed = n end
        if jumpNames[normalized] and not jump then jump = n end
    end
    for _, root in ipairs(roots) do
        if root then
            for name, value in pairs(root:GetAttributes()) do accept(name, value) end
            for _, item in ipairs(root:GetDescendants()) do
                local value
                if item:IsA("NumberValue") or item:IsA("IntValue") or item:IsA("StringValue") then
                    value = item.Value
                    accept(item.Name, value)
                elseif item:IsA("TextLabel") or item:IsA("TextButton") then
                    local textValue = item.Text
                    local name = normalizeStatName(item.Name)
                    if speedNames[name] then accept(item.Name, textValue)
                    elseif jumpNames[name] then accept(item.Name, textValue)
                    else
                        local lower = tostring(textValue):lower()
                        if lower:find("movement%s*speed") then accept("MovementSpeed", textValue) end
                        if lower:find("jump%s*power") then accept("JumpPower", textValue) end
                    end
                end
                if speed and jump then break end
            end
        end
        if speed and jump then break end
    end
    profile.gameStatSpeed, profile.gameStatJumpPower = speed, jump
    Navigation.Movement.profile = profile
    return speed, jump
end
function Navigation.Movement.refresh(hum)
    hum = hum or getHumanoid()
    local profile = Navigation.Movement.profile or {}
    local speed, jumpHeight, jumpPower = 16, 7, 50
    local gameSpeed, gameJump = Navigation.Movement.readBeeSwarmStats(false)
    if hum then
        pcall(function() speed = math.max(1, tonumber(hum.WalkSpeed) or speed) end)
        pcall(function()
            if hum.UseJumpPower then
                jumpPower = math.max(0, tonumber(hum.JumpPower) or jumpPower)
                local gravity = math.max(1, workspace.Gravity)
                jumpHeight = (jumpPower * jumpPower) / (2 * gravity)
            else
                jumpHeight = math.max(0, tonumber(hum.JumpHeight) or jumpHeight)
                jumpPower = math.sqrt(2 * math.max(1, workspace.Gravity) * jumpHeight)
            end
        end)
    end
    -- Prefer an exact Bee Swarm stat surfaced by the client UI/attributes when
    -- available; otherwise use the live Humanoid values. The physical Humanoid
    -- remains the fallback and the observed jump height caps optimistic estimates.
    if gameSpeed then speed = gameSpeed end
    if gameJump then
        jumpPower = gameJump
        jumpHeight = (jumpPower * jumpPower) / (2 * math.max(1, workspace.Gravity))
    end
    local usableJump = math.clamp(jumpHeight * 0.82, 1, 18)
    if profile.observedJumpHeight and profile.observedJumpHeight > 0 then
        usableJump = math.min(usableJump, profile.observedJumpHeight * 1.10)
    end
    local spacing = math.clamp(10 - speed * 0.22, 4, 8)
    local prepDistance = math.clamp(3.5 + speed * 0.20, 4, 12)
    profile.speed, profile.jumpPower, profile.jumpHeight = speed, jumpPower, jumpHeight
    profile.speedSource = gameSpeed and "Bee Swarm stat" or "Humanoid.WalkSpeed"
    profile.jumpSource = gameJump and "Bee Swarm stat" or
        (hum and hum.UseJumpPower and "Humanoid.JumpPower" or "Humanoid.JumpHeight")
    profile.canJump = jumpHeight >= 2.5 and jumpPower > 0
    profile.agentJumpHeight, profile.waypointSpacing = usableJump, spacing
    profile.jumpPreparationDistance = prepDistance
    profile.updatedAt = os.clock()
    Navigation.Movement.profile = profile
    return profile
end
function Navigation.Movement.observeJump(rise)
    if type(rise) ~= "number" or rise ~= rise or rise <= 0 or rise > 40 then return end
    local profile = Navigation.Movement.profile or Navigation.Movement.refresh()
    local previous = tonumber(profile.observedJumpHeight)
    profile.observedJumpHeight = previous and (previous * 0.65 + rise * 0.35) or rise
    profile.updatedAt = os.clock()
end

local function createPath(settings)
    -- Clone static presets and adapt them to the current Humanoid capabilities.
    -- AgentJumpHeight is a planner constraint, not a command that changes physics.
    local profile = Navigation.Movement.refresh()
    local source = settings or STRICT_AGENT
    local dynamic = {}
    for key, value in pairs(source) do dynamic[key] = value end
    dynamic.AgentCanJump = source.AgentCanJump ~= false and profile.canJump
    -- All agent sizes use the same current physical jump envelope; preset tiers
    -- still vary radius/height/spacing, but cannot impose stale fixed jump limits.
    dynamic.AgentJumpHeight = math.max(1, profile.agentJumpHeight)
    dynamic.WaypointSpacing = math.min(tonumber(source.WaypointSpacing) or profile.waypointSpacing,
        profile.waypointSpacing)
    return PathfindingService:CreatePath(dynamic)
end
local function flatDistance(a, b) return Vector3.new(a.X-b.X, 0, a.Z-b.Z).Magnitude end
local function isAtSprout(root, target)
    if not root or not targetIsValid(target) then return false end
    return flatDistance(root.Position, target.Position) <= DIRECT_ARRIVE_RADIUS
        and math.abs(root.Position.Y - target.Position.Y) <= DIRECT_ARRIVE_VERTICAL
end
local function getRootHeightOffset(char)
    char = char or getCharacter()
    local root = char and char:FindFirstChild("HumanoidRootPart")
    local hum = char and char:FindFirstChildOfClass("Humanoid")
    if not root or not hum then return 3 end
    return hum.HipHeight + root.Size.Y / 2 + 0.15
end
local function makeRayParams(target)
    local ignore = {SproutFolder, target}
    if pathVizFolder then table.insert(ignore, pathVizFolder) end
    for _, p in ipairs(Players:GetPlayers()) do
        if p.Character then table.insert(ignore, p.Character) end
    end
    local rp = RaycastParams.new()
    rp.FilterType = Enum.RaycastFilterType.Exclude
    rp.FilterDescendantsInstances = ignore
    rp.IgnoreWater = true; rp.RespectCanCollide = true
    return rp
end
local function projectToGround(pos, target, char, refYs, params)
    params = params or makeRayParams(target)
    if type(refYs) == "number" then refYs = {refYs} end
    local root = char and char:FindFirstChild("HumanoidRootPart")
    local hum = char and char:FindFirstChildOfClass("Humanoid")
    if not root or not hum then return nil end
    local rh = getRootHeightOffset(char)
    local best, bestScore
    for _, refY in ipairs(refYs) do
        local origin = Vector3.new(pos.X, refY + 20, pos.Z)
        local r = workspace:Raycast(origin, Vector3.new(0, -120, 0), params)
        if r and math.abs(r.Position.Y - refY) <= 30 then
            local score = math.abs(r.Position.Y - root.Position.Y)
            if not best or score < bestScore then
                best = r.Position + Vector3.new(0, rh + 0.15, 0)
                bestScore = score
            end
        end
    end
    return best
end
local function getApproachPositions(tpos, rpos)
    local c = {tpos}
    for i = 0, 7 do
        local a = (math.pi*2*i)/8
        local d = Vector3.new(math.cos(a), 0, math.sin(a))
        for _, r in ipairs({4, 8}) do table.insert(c, tpos + d*r) end
    end
    table.sort(c, function(a, b) return flatDistance(a, rpos) < flatDistance(b, rpos) end)
    return c
end

-- Fix22: is the sprout noticeably above ground (flower top / floating)?
local function isSproutElevated(sprout, params)
    params = params or makeRayParams(sprout)
    local y = sprout.Position.Y + 5
    for _ = 1, 6 do
        local r = workspace:Raycast(
            Vector3.new(sprout.Position.X, y, sprout.Position.Z),
            Vector3.new(0, -(y + 100), 0),
            params
        )
        if not r then return false end
        local diff = sprout.Position.Y - r.Position.Y
        if diff > ELEVATED_THRESHOLD then return true end
        y = r.Position.Y - 1
    end
    return false
end

-- Find a walkable surface near the sprout. Flower tops are valid collidable
-- surfaces, so do not raycast through them merely to reach lower terrain.
local function findGroundNearSprout(sprout, root, params)
    params = params or makeRayParams(sprout)
    local function surfaceAt(x, z)
        local originY = math.max(root.Position.Y, sprout.Position.Y) + 24
        local hit = workspace:Raycast(Vector3.new(x, originY, z),
            Vector3.new(0, -120, 0), params)
        if not hit or hit.Normal.Y < 0.55 then return nil end
        local surfaceY = hit.Position.Y
        -- Prefer surfaces near the sprout's own elevation. Permit a lower
        -- nearby surface as a fallback for ordinary ground-level approaches.
        local targetDelta = math.abs(surfaceY - sprout.Position.Y)
        local rootDelta = math.abs(surfaceY - root.Position.Y)
        if targetDelta <= 9 or rootDelta <= 8 then
            return hit.Position + Vector3.new(0, getRootHeightOffset(root.Parent), 0)
        end
        return nil
    end
    local candidates = getApproachPositions(sprout.Position, root.Position)
    local best, bestScore
    for _, cand in ipairs(candidates) do
        local ground = surfaceAt(cand.X, cand.Z)
        if ground then
            local score = flatDistance(ground, sprout.Position)
                + math.abs(ground.Y - sprout.Position.Y) * 0.65
            if not bestScore or score < bestScore then best, bestScore = ground, score end
        end
    end
    if best then return best end
    local zone = getFieldZoneForSprout(sprout)
    if zone then return surfaceAt(zone.cf.Position.X, zone.cf.Position.Z) end
    return nil
end

-- Fix22: is a direct MoveTo to the sprout safe? (no wall, close enough)
local function canDirectApproach(sproutPos, rootPos, params)
    local dy = sproutPos.Y - rootPos.Y
    if math.abs(dy) > DIRECT_APPROACH_HEIGHT then return false end
    local flat = Vector3.new(sproutPos.X - rootPos.X, 0, sproutPos.Z - rootPos.Z)
    if flat.Magnitude > DIRECT_APPROACH_RANGE then return false end
    if flat.Magnitude < 1 then return true end
    local hit = workspace:Raycast(
        rootPos + Vector3.new(0, 1.5, 0),
        flat.Unit * flat.Magnitude,
        params
    )
    if hit and math.abs(hit.Normal.Y) < 0.4 then return false end
    return true
end

local triggerJump
local monitorAuxJump

-- Fix22: drive the humanoid directly at the sprout (last-mile navigation)
local function directApproach(sprout, params, gen)
    local hum, root = getHumanoid(), getRoot()
    if not hum or not root then return false end
    local targetXZ = Vector3.new(sprout.Position.X, root.Position.Y, sprout.Position.Z)
    local startedAt = os.clock()
    local movementProfile = Navigation.Movement.refresh(hum)
    local directDistance = flatDistance(root.Position, sprout.Position)
    local directTimeout = math.clamp(directDistance / math.max(4, movementProfile.speed) * 2.2 + 1.0, 3.0, 9.0)
    local lastPos, lastProgressAt, lastJumpAt = root.Position, os.clock(), 0
    local trace, lastTracePos = {root.Position}, root.Position
    while os.clock() - startedAt < directTimeout do
        if gen ~= movementGeneration or not isCurrentRun() then return false end
        if not targetIsValid(sprout) or not root.Parent or hum.Health <= 0 then return false end
        local pos = root.Position
        if flatDistance(pos, sprout.Position) <= DIRECT_ARRIVE_RADIUS
            and math.abs(pos.Y - sprout.Position.Y) <= DIRECT_ARRIVE_VERTICAL then
            if (pos-lastTracePos).Magnitude > 0.75 then table.insert(trace,pos) end
            return true, trace
        end
        if (pos-lastTracePos).Magnitude > 1.5 then
            table.insert(trace,pos); lastTracePos=pos
        end
        targetXZ = Vector3.new(sprout.Position.X, pos.Y, sprout.Position.Z)
        hum:MoveTo(targetXZ)
        movementProfile = Navigation.Movement.refresh(hum)
        local stallThreshold = math.clamp(0.95 - movementProfile.speed * 0.025, 0.40, 0.85)
        if os.clock() - lastProgressAt > stallThreshold
            and os.clock() - lastJumpAt > math.clamp(1.0 - movementProfile.speed * 0.01, 0.55, 0.9)
            and hum.FloorMaterial ~= Enum.Material.Air then
            local to = Vector3.new(sprout.Position.X - pos.X, 0, sprout.Position.Z - pos.Z)
            if to.Magnitude > 0.1 then
                local dir = to.Unit
                local probeDistance = math.clamp(movementProfile.speed * 0.25, 4, 10)
                local landingDistance = math.clamp(movementProfile.speed * 0.30, 5, 10)
                local low = workspace:Raycast(pos + Vector3.new(0, -1.2, 0), dir * probeDistance, params)
                local mid = workspace:Raycast(pos + Vector3.new(0, 1.0, 0), dir * probeDistance, params)
                local high = workspace:Raycast(pos + Vector3.new(0, 3.0, 0), dir * probeDistance, params)
                local landing = workspace:Raycast(
                    pos + dir * landingDistance + Vector3.new(0, 5, 0), Vector3.new(0, -14, 0), params)
                if low and not mid and not high and landing
                    and landing.Position.Y >= pos.Y - 7
                    and landing.Position.Y <= pos.Y + 3.5 then
                    lastJumpAt = os.clock()
                    if monitorAuxJump then monitorAuxJump(hum,root,sprout.Position,sprout,gen,"direct-approach")
                    else triggerJump(hum) end
                end
            end
        end
        if flatDistance(pos, lastPos) >= 0.5 then
            lastPos = pos
            lastProgressAt = os.clock()
        end
        task.wait(0.05)
    end
    return false, trace
end

-- Fix29: Roblox's public Path API does not expose CalculationSecondsTimeout.
-- Bound how long the follower waits and keep one in-flight engine request.
-- ComputeAsync cannot be cancelled through the public API; a late result is discarded.
local activePathCompute = nil
function Navigation.Native.computePath(s, g, settings)
    if activePathCompute then
        local busy = activePathCompute
        -- Wait for the running request to finish (its result is discarded, but
        -- the engine is free again) rather than failing every attempt at once.
        local waitUntil = os.clock() + COMPUTE_BUSY_WAIT
        while not busy.finished and os.clock() < waitUntil do task.wait(0.02) end
        if activePathCompute == busy and not busy.finished then
            if os.clock() - busy.startedAt < PATH_BUDGET_SECONDS then
                return nil, "ComputeBusy"
            end
            activePathCompute = nil
            pcall(function() if busy.thread and task.cancel then task.cancel(busy.thread) end end)
        end
    end
    local created, p = pcall(createPath, settings)
    if not created or not p then return nil, "ComputeError" end

    local request = {finished = false, path = nil, err = nil, startedAt = os.clock(), thread = nil}
    activePathCompute = request
    local spawned, thread = pcall(function()
        return task.spawn(function()
            local ok = pcall(function()
                p:ComputeAsync(s, g)
                if p.Status ~= Enum.PathStatus.Success then
                    request.err = tostring(p.Status):gsub("Enum%.PathStatus%.", "")
                    return
                end
                local w = p:GetWaypoints()
                if #w < 2 then request.err = "TooFewWaypoints"; return end
                request.path = p
            end)
            if not ok then request.err = "ComputeError" end
            request.finished = true
            if activePathCompute == request then activePathCompute = nil end
        end)
    end)
    if not spawned then
        if activePathCompute == request then activePathCompute = nil end
        return nil, "ComputeError"
    end
    request.thread = thread

    local deadline = os.clock() + COMPUTE_TIMEOUT
    while not request.finished and os.clock() < deadline do task.wait(0.02) end
    if not request.finished then return nil, "ComputeTimeout" end
    return request.path, request.err
end

local MAX_PATH_ATTEMPTS, RELAXED_ATTEMPTS, CHUNK_DISTANCE, BEST_OF_PATHS = 6, 3, 30, 3
local function pathLength(w)
    local l = 0
    for i = 2, #w do l += (w[i].Position - w[i-1].Position).Magnitude end
    return l
end

local CARDINAL_DIRS = {
    {name = "N", v = Vector3.new(0, 0, -1)},
    {name = "S", v = Vector3.new(0, 0, 1)},
    {name = "E", v = Vector3.new(1, 0, 0)},
    {name = "W", v = Vector3.new(-1, 0, 0)},
}
local CARDINAL_RADIUS = 6          -- studs from the Sprout
local CARDINAL_SUCCESS_LIMIT = 2   -- compare this many valid routes
local CARD_PROBES = {}
for i = 0, 7 do
    local a = i * math.pi / 4
    table.insert(CARD_PROBES, Vector3.new(math.cos(a), 0, math.sin(a)))
end

-- Lower is better. Estimates how much trouble this side will give you.
local function scoreApproachPoint(ground, sproutPos, params)
    local score = 0

    -- 1) Is the last stretch from this point to the Sprout blocked?
    local toSprout = Vector3.new(sproutPos.X - ground.X, 0, sproutPos.Z - ground.Z)
    local len = toSprout.Magnitude
    if len > 0.5 then
        local dir = toSprout / len
        for _, h in ipairs({-1.5, 0.5, 2.0}) do
            if workspace:Raycast(ground + Vector3.new(0, h, 0), dir * len, params) then
                score += 8
            end
        end
    end

    -- 2) Softly penalize remembered failures without making them forbidden.
    local memorySystem = Navigation.StuckMemory
    if memorySystem and memorySystem.penaltyAt then
        score += memorySystem.penaltyAt(ground) * 0.35
    end

    -- 3) Is the point crowded by steep surfaces (walls, trunks)?
    for _, d in ipairs(CARD_PROBES) do
        local hit = workspace:Raycast(ground, d * 3, params)
        if hit and math.abs(hit.Normal.Y) < 0.5 then
            score += 2
        end
    end
    return score
end

-- Fix25: chained hops ---------------------------------------------------
-- Long direct paths often fail. Instead, route in hops (45 studs, then 30,
-- then 18 if a hop fails), starting each hop where the previous one ended, and
-- join them into ONE long route. A complete chain reaches `goalPoint`; if the
-- time budget runs out first, the long partial route is still returned.
local CHAIN_HOP_DISTANCES = {45, 30, 18}
local CHAIN_MAX_HOPS = 14
local CHAIN_FIRST_DISTANCE = 60  -- trips longer than this go to chaining as soon as the direct path fails

local function buildChainedRoute(root, target, goalPoint, char, params, overBudget)
    local agents = {STRICT_AGENT, RELAXED_AGENT, TINY_AGENT}
    local merged, segments = {}, {}
    local current = root.Position

    local function append(path, waypoints)
        -- Segment-local waypoint 1 is the preceding segment's final waypoint.
        local offset = #merged == 0 and 0 or #merged - 1
        table.insert(segments, {path = path, offset = offset})
        for i, wp in ipairs(waypoints) do
            if #merged == 0 or i > 1 then
                table.insert(merged, {Position = wp.Position, Action = wp.Action})
            elseif wp.Action == Enum.PathWaypointAction.Jump then
                -- Preserve a jump action at a shared boundary, too.
                merged[#merged].Action = Enum.PathWaypointAction.Jump
            end
        end
    end

    for _ = 1, CHAIN_MAX_HOPS do
        if overBudget() or not targetIsValid(target) then break end
        local remaining = Vector3.new(goalPoint.X - current.X, 0, goalPoint.Z - current.Z)
        local dist = remaining.Magnitude

        if dist <= CHAIN_HOP_DISTANCES[1] + 5 then
            for _, agent in ipairs(agents) do
                if overBudget() then break end
                local p = Navigation.Native.computePath(current, goalPoint, agent)
                if p then
                    append(p, p:GetWaypoints())
                    return {waypoints = merged, segments = segments, complete = true}
                end
            end
            break
        end

        if workspace.StreamingEnabled then
            pcall(function()
                Player:RequestStreamAroundAsync(
                    current + remaining.Unit * CHAIN_HOP_DISTANCES[1], 1)
            end)
        end

        local step, stepWaypoints = nil, nil
        for _, hopDist in ipairs(CHAIN_HOP_DISTANCES) do
            if hopDist < dist then
                local sub = projectToGround(
                    current + remaining.Unit * hopDist, target, char, current.Y, params)
                if sub then
                    for _, agent in ipairs(agents) do
                        if overBudget() then break end
                        local p = Navigation.Native.computePath(current, sub, agent)
                        if p then
                            local w = p:GetWaypoints()
                            if flatDistance(current, w[#w].Position) >= 1 then
                                step, stepWaypoints = p, w
                                break
                            end
                        end
                    end
                end
            end
            if step then break end
        end
        if not step then break end

        append(step, stepWaypoints)
        current = stepWaypoints[#stepWaypoints].Position
    end

    if #merged >= 2 then
        return {waypoints = merged, segments = segments, complete = false}
    end
    return nil
end

-- Fix31 (experimental): connect the ground next to an elevated Sprout to the
-- surface the Sprout sits on with a client-side PathfindingLink, so the planner
-- can produce a route ONTO it. The link's first waypoint becomes a Jump.
-- Roblox documents links as world objects; whether instances a client creates
-- affect that client's pathfinding is unverified, so this only runs after the
-- normal ground + direct approach has failed twice, and it logs what happens.
local LINK_LABEL = "SFSproutJump"
local function clearNavLinks()
    if navLinkFolder then pcall(function() navLinkFolder:Destroy() end) end
    navLinkFolder = nil
end

local function tryClientLinkRoute(root, target, groundNear, params)
    if not USE_CLIENT_LINKS or not groundNear then return nil end
    local resultPath, resultWps
    local ok, err = pcall(function()
        clearNavLinks()
        navLinkFolder = Instance.new("Folder")
        navLinkFolder.Name = "SproutFinderNavLinks"
        navLinkFolder.Parent = workspace

        local function anchorAt(pos, name)
            local part = Instance.new("Part")
            part.Name = name
            part.Anchored = true
            part.CanCollide = false
            part.CanQuery = false
            part.CanTouch = false
            part.Transparency = 1
            part.Size = Vector3.new(1, 1, 1)
            part.Position = pos
            part.Parent = navLinkFolder
            local att = Instance.new("Attachment")
            att.Parent = part
            return att
        end

        -- top of the surface the Sprout sits on (first hit just below it)
        local hit = workspace:Raycast(
            target.Position + Vector3.new(0, 1, 0), Vector3.new(0, -12, 0), params)
        local top = hit and hit.Position or target.Position

        local link = Instance.new("PathfindingLink")
        link.Attachment0 = anchorAt(groundNear, "LinkStart")
        link.Attachment1 = anchorAt(top, "LinkEnd")
        link.IsBidirectional = false
        link.Label = LINK_LABEL
        link.Parent = navLinkFolder
        task.wait(0.2) -- let the navigation mesh pick the new link up

        local settings = {}
        for k, v in pairs(STRICT_AGENT) do settings[k] = v end
        settings.Costs = {Water = 20, [LINK_LABEL] = 1}

        local p, perr = Navigation.Native.computePath(root.Position, top, settings)
        if not p then
            print("[Sprout Link " .. SCRIPT_VERSION .. "] no route through link (" .. tostring(perr) .. ")")
            return
        end
        local out, converted = {}, false
        for _, wp in ipairs(p:GetWaypoints()) do
            local label = ""
            pcall(function() label = wp.Label or "" end)
            local action = wp.Action
            if label == LINK_LABEL or action == Enum.PathWaypointAction.Custom then
                -- only the link START is a jump; the end is just where we land
                action = (not converted) and Enum.PathWaypointAction.Jump
                    or Enum.PathWaypointAction.Walk
                converted = true
            end
            table.insert(out, {Position = wp.Position, Action = action})
        end
        print(string.format("[Sprout Link %s] link route: %d waypoints, jumpWaypoint=%s",
            SCRIPT_VERSION, #out, tostring(converted)))
        resultPath, resultWps = {chained = true, segments = {}}, out
    end)
    clearNavLinks()
    if not ok then warn("[Sprout Link] " .. tostring(err)) end
    return resultPath, resultWps
end

local function findApproachPath(root, target, failedGoals, primaryAgent, options)
    local char = getCharacter()
    if not char then return nil, nil, "Character unavailable" end
    local hum = getHumanoid()
    local waited = 0
    while hum and hum.FloorMaterial == Enum.Material.Air and waited < 2 do
        task.wait(0.05); waited += 0.05
    end
    if not root.Parent then return nil, nil, "Character unavailable" end

    -- Docs: client-side paths can fail when the destination area isn't streamed in.
    -- Ask the engine to stream it (short timeout so planning is never held up long).
    if workspace.StreamingEnabled and
        flatDistance(root.Position, target.Position) > 80 then
        pcall(function()
            Player:RequestStreamAroundAsync(target.Position, 1.5)
        end)
    end

    local primary = primaryAgent or STRICT_AGENT
    local startedAt = os.clock()
    local function overBudget() return os.clock() - startedAt > PATH_BUDGET_SECONDS end
    local params = makeRayParams(target)
    local refYs = {math.min(target.Position.Y, root.Position.Y), target.Position.Y}
    local candidates = getApproachPositions(target.Position, root.Position)

    local tally, grounded = {}, {}
    local function record(l) tally[l] = (tally[l] or 0) + 1 end
    local function failure(reason)
        if DEBUG_PATHING then
            local parts = {}
            for l, c in pairs(tally) do table.insert(parts, l .. " x" .. c) end
            warn(string.format(
                "[Sprout Path " .. SCRIPT_VERSION .. "] FAILED (%s) | root=%s target=%s dist=%.0f streaming=%s grounded=%d | %s",
                tostring(reason), tostring(root.Position), tostring(target.Position),
                (target.Position - root.Position).Magnitude,
                tostring(workspace.StreamingEnabled), #grounded, table.concat(parts, ", ")))
        end
        return nil, nil, reason, nil, grounded
    end

    local function buildGrounded(skipFailed)
        local list = {}
        for i = 1, #candidates do
            if #list >= MAX_PATH_ATTEMPTS then break end
            local g = projectToGround(candidates[i], target, char, refYs, params)
            if g then
                local skip = false
                if skipFailed then
                    for _, bad in ipairs(failedGoals or {}) do
                        if flatDistance(g, bad) < 6 then skip = true; break end
                    end
                end
                if not skip then table.insert(list, g) end
            end
        end
        return list
    end

    grounded = buildGrounded(true)
    -- If failed goals have excluded EVERY approach point, forget them and retry
    -- (otherwise every later attempt would return "NoGround" forever).
    if #grounded == 0 and failedGoals and #failedGoals > 0 then
        table.clear(failedGoals)
        grounded = buildGrounded(false)
    end
    table.sort(grounded, function(a, b)
        local mem = Navigation.StuckMemory
        local pa = math.abs(a.Y - root.Position.Y) + (mem and mem.penaltyAt and mem.penaltyAt(a) or 0)
        local pb = math.abs(b.Y - root.Position.Y) + (mem and mem.penaltyAt and mem.penaltyAt(b) or 0)
        return pa < pb
    end)

    local tripDistance = flatDistance(root.Position, target.Position)
    local longTrip = tripDistance > CHAIN_FIRST_DISTANCE
    local chainGoal = nil

    -- Pass L (Fix31, experimental): ground + direct approach already failed twice for
    -- an elevated Sprout -> plan onto its surface through a client-side PathfindingLink.
    if options and options.link and USE_CLIENT_LINKS and not overBudget()
        and isSproutElevated(target, params) then
        local groundNear = findGroundNearSprout(target, root, params)
        local lp, lw = tryClientLinkRoute(root, target, groundNear, params)
        if lp then
            return lp, lw, nil, groundNear, nil, "link"
        end
        record("link:none")
    end

    -- Pass 0: four directions around the Sprout (N, S, E, W), best side first
    do
        local sides = {}
        for _, d in ipairs(CARDINAL_DIRS) do
            local g = projectToGround(
                target.Position + d.v * CARDINAL_RADIUS, target, char, refYs, params)
            if g then
                local skip = false
                for _, bad in ipairs(failedGoals or {}) do
                    if flatDistance(g, bad) < 3 then skip = true; break end
                end
                if not skip then
                    table.insert(sides, {
                        pos = g, name = d.name,
                        score = scoreApproachPoint(g, target.Position, params)
                            + flatDistance(g, root.Position) * 0.05,
                    })
                end
            end
        end
        table.sort(sides, function(a, b) return a.score < b.score end)
        if sides[1] then chainGoal = sides[1].pos end

        local cbest, cwps, ccost, cgoal, cname
        local successes = 0
        for _, side in ipairs(sides) do
            if successes >= CARDINAL_SUCCESS_LIMIT or overBudget() then break end
            if not targetIsValid(target) then return nil, nil, "Target disappeared" end
            local p, err = Navigation.Native.computePath(root.Position, side.pos, primary)
            if p then
                successes += 1
                local w = p:GetWaypoints()
                local cost = pathLength(w) + side.score * 2
                local mem = Navigation.StuckMemory
                if mem and mem.penaltyForWaypoints then cost += mem.penaltyForWaypoints(w) end
                for _, wp in ipairs(w) do
                    if wp.Action == Enum.PathWaypointAction.Jump then cost += 6 end
                end
                if not cbest or cost < ccost then
                    cbest, cwps, ccost, cgoal, cname = p, w, cost, side.pos, side.name
                end
            else
                record("side" .. side.name .. ":" .. tostring(err))
                if longTrip then break end -- long direct paths fail; go chain hops instead
            end
        end
        if cbest then
            if DEBUG_PATHING then
                print("[Sprout Path " .. SCRIPT_VERSION .. "] approach side " .. cname)
            end
            return cbest, cwps, nil, cgoal, nil, "cardinal"
        end
    end

    -- Pass 0b (Fix25): long trip and the direct route failed -> chain hops
    if longTrip and not overBudget() then
        local goalPoint = chainGoal or grounded[1]
        if goalPoint then
            local chain = buildChainedRoute(root, target, goalPoint, char, params, overBudget)
            if chain then
                if DEBUG_PATHING then
                    print(string.format("[Sprout Path " .. SCRIPT_VERSION .. "] chained route: %d waypoints, %s",
                        #chain.waypoints, chain.complete and "complete" or "partial"))
                end
                return {chained = true, segments = chain.segments}, chain.waypoints, nil,
                    chain.complete and goalPoint or nil, nil,
                    chain.complete and "chained" or "chained-partial"
            end
            record("chain:failed")
        end
    end

    -- Pass 1: strict agent over the 8-direction ring candidates
    local best, bwp, bcost, bgoal, succ = nil, nil, math.huge, nil, 0
    for i = 1, #grounded do
        if succ >= BEST_OF_PATHS or overBudget() then break end
        if not targetIsValid(target) then return nil, nil, "Target disappeared" end
        local p, err = Navigation.Native.computePath(root.Position, grounded[i], primary)
        if p then
            local w = p:GetWaypoints(); local c = pathLength(w); succ += 1
            local mem = Navigation.StuckMemory
            if mem and mem.penaltyForWaypoints then c += mem.penaltyForWaypoints(w) end
            if c < bcost then best, bwp, bcost, bgoal = p, w, c, grounded[i] end
        else
            record("strict:" .. tostring(err))
        end
    end
    if best then return best, bwp, nil, bgoal end
    if overBudget() then return failure("Timeout") end

    local passes = {
        {"strict", STRICT_AGENT},
        {"thin", RELAXED_AGENT},
        {"tiny", TINY_AGENT},
    }

    -- Pass 1b: field route for elevated Sprouts (moved up from the end)
    if not overBudget() and isSproutElevated(target, params) then
        local groundNear = findGroundNearSprout(target, root, params)
        if groundNear then
            for _, pass in ipairs(passes) do
                if overBudget() then break end
                if not targetIsValid(target) then return nil, nil, "Target disappeared" end
                local p, err = Navigation.Native.computePath(root.Position, groundNear, pass[2])
                if p then
                    if DEBUG_PATHING then
                        print("[Sprout Path " .. SCRIPT_VERSION .. "] field route via " .. pass[1])
                    end
                    return p, p:GetWaypoints(), nil, groundNear, nil, "field"
                end
                record("field-" .. pass[1] .. ":" .. tostring(err))
            end
        else
            record("field:NoGroundNearSprout")
        end
    end

    -- Pass 2: thin agent
    for i = 1, math.min(RELAXED_ATTEMPTS, #grounded) do
        if overBudget() then return failure("Timeout") end
        if not targetIsValid(target) then return nil, nil, "Target disappeared" end
        local p, err = Navigation.Native.computePath(root.Position, grounded[i], RELAXED_AGENT)
        if p then return p, p:GetWaypoints(), nil, grounded[i] end
        record("thin:" .. tostring(err))
    end

    -- Pass 2b: tiny agent
    for i = 1, math.min(RELAXED_ATTEMPTS, #grounded) do
        if overBudget() then return failure("Timeout") end
        if not targetIsValid(target) then return nil, nil, "Target disappeared" end
        local p, err = Navigation.Native.computePath(root.Position, grounded[i], TINY_AGENT)
        if p then return p, p:GetWaypoints(), nil, grounded[i] end
        record("tiny:" .. tostring(err))
    end

    -- Pass 3: multi-distance chunking
    local off = target.Position - root.Position
    local flat = Vector3.new(off.X, 0, off.Z)
    for _, chunkDist in ipairs({20, 35, 50}) do
        if flat.Magnitude <= chunkDist then break end
        if overBudget() then return failure("Timeout") end
        local sp = root.Position + flat.Unit * chunkDist
        local sg = projectToGround(sp, target, char, refYs, params)
        if sg then
            for _, pass in ipairs(passes) do
                if overBudget() then return failure("Timeout") end
                local p, err = Navigation.Native.computePath(root.Position, sg, pass[2])
                if p then return p, p:GetWaypoints(), nil, nil end
                record(string.format("chunk%d-%s:%s", chunkDist, pass[1], tostring(err)))
            end
        else
            record("chunk" .. chunkDist .. ":NoGround")
        end
    end

    -- Pass 4: alternate start heights
    local feet = Vector3.new(0, 2.5, 0)
    local starts = {
        {"root", root.Position},
        {"feet", root.Position - feet},
        {"lifted", root.Position + Vector3.new(0, 3, 0)},
    }
    local goals = {}
    for i = 1, math.min(RELAXED_ATTEMPTS, #grounded) do
        table.insert(goals, {"g" .. i, grounded[i]})
    end
    for _, s in ipairs(starts) do
        for _, g in ipairs(goals) do
            if overBudget() then return failure("Timeout") end
            if not targetIsValid(target) then return nil, nil, "Target disappeared" end
            local p, err = Navigation.Native.computePath(s[2], g[2], TINY_AGENT)
            if p then
                if DEBUG_PATHING then
                    print("[Sprout Path] recovered via start=" .. s[1] .. " goal=" .. g[1])
                end
                return p, p:GetWaypoints(), nil, g[2]
            end
            record("alt-" .. s[1] .. "/" .. g[1] .. ":" .. tostring(err))
        end
    end

    -- Pass 5: 12-stud probe hop
    local pr = "skipped"
    if flat.Magnitude > TARGET_REACHED_DISTANCE and not overBudget() then
        local pg = projectToGround(root.Position + flat.Unit * 12, target, char, refYs, params)
        if pg then
            local p, err = Navigation.Native.computePath(root.Position, pg, TINY_AGENT)
            if p then
                if DEBUG_PATHING then print("[Sprout Path] using 12-stud hop route") end
                return p, p:GetWaypoints(), nil, nil
            end
            pr = tostring(err)
        else
            pr = "NoGround"
        end
    end
    record("probe12:" .. pr)
    if #grounded == 0 then record("NoGround(all)") end
    return failure((#grounded == 0) and "NoGround" or "NoPath")
end

--==================================================
-- ROUTE SMOOTHING
--==================================================
local SMOOTH_PATHS, MAX_SMOOTH_LOOKAHEAD = false, 8
local DEJUMP_MAX_RISE, CLEARANCE_DISTANCE, MAX_NUDGE = 1.0, 3, 2.5
local NUDGE_DIRECTIONS = {}
for i = 0, 7 do
    local a = i * math.pi / 4
    table.insert(NUDGE_DIRECTIONS, Vector3.new(math.cos(a), 0, math.sin(a)))
end
local function segmentClear(a, b, params, gt)
    gt = gt or 2.5
    local f = Vector3.new(b.X-a.X, 0, b.Z-a.Z)
    local len = f.Magnitude
    if len < 0.5 then return true end
    local dir = f / len
    local side = Vector3.new(-dir.Z, 0, dir.X)
    local delta = b - a
    local hw = AGENT_RADIUS + 0.25
    for _, lat in ipairs({-hw, 0, hw}) do
        for _, ht in ipairs({1.2, 2.6, math.max(1.2, AGENT_HEIGHT - 0.5)}) do
            if workspace:Raycast(a + side*lat + Vector3.new(0, ht, 0), delta, params) then return false end
        end
    end
    local steps = math.max(1, math.floor(len / 4))
    local rootOffset = getRootHeightOffset()
    for s = 1, steps do
        local p = a:Lerp(b, s/steps)
        local g = workspace:Raycast(p + Vector3.new(0, 3, 0), Vector3.new(0, -9, 0), params)
        if not g or math.abs((g.Position.Y + rootOffset) - p.Y) > gt then return false end
    end
    return true
end
local function smoothWaypoints(w, params)
    local cnt, route = #w, {}
    local actions = {}
    for i = 1, cnt do
        local a = w[i].Action
        -- Preserve Roblox's Jump action. The route follower now executes jump
        -- waypoints explicitly; smoothing must never silently erase them.
        if a == Enum.PathWaypointAction.Jump then
            a = Enum.PathWaypointAction.Jump
        end
        actions[i] = a
    end
    local function add(i)
        table.insert(route, {Position=w[i].Position, Action=actions[i], Index=i})
    end
    add(1)
    local i = 1
    while i < cnt do
        local ni = i + 1
        if SMOOTH_PATHS then
            local lim = math.min(cnt, i + MAX_SMOOTH_LOOKAHEAD)
            for k = i + 1, lim do
                if actions[k] == Enum.PathWaypointAction.Jump then lim = k - 1; break end
            end
            for j = lim, i + 2, -1 do
                if segmentClear(w[i].Position, w[j].Position, params) then ni = j; break end
            end
        end
        add(ni); i = ni
    end
    return route
end
local function nudgeRoute(route, params)
    for i = 2, #route - 1 do
        local wp = route[i]
        if wp.Action ~= Enum.PathWaypointAction.Jump then
            local push = Vector3.zero
            local origin = wp.Position + Vector3.new(0, 1.5, 0)
            for _, d in ipairs(NUDGE_DIRECTIONS) do
                local hit = workspace:Raycast(origin, d * CLEARANCE_DISTANCE, params)
                if hit and math.abs(hit.Normal.Y) < 0.5 then
                    push -= d * (CLEARANCE_DISTANCE - hit.Distance)
                end
            end
            local m = push.Magnitude
            if m > 0.2 then
                if m > MAX_NUDGE then push = push.Unit * MAX_NUDGE end
                local c = wp.Position + push
                local g = workspace:Raycast(c + Vector3.new(0, 3, 0), Vector3.new(0, -8, 0), params)
                if g and math.abs((g.Position.Y + getRootHeightOffset()) - wp.Position.Y) <= 1.5 then
                    local candidate = Vector3.new(c.X,
                        g.Position.Y + getRootHeightOffset(), c.Z)
                    local prev = route[i - 1].Position
                    local nextPos = route[i + 1].Position
                    if segmentClear(prev, candidate, params)
                        and segmentClear(candidate, nextPos, params) then
                        wp.Position = candidate
                    end
                end
            end
        end
    end
    return route
end

--==================================================
-- ROUTE FOLLOWER
--==================================================
-- Fix24: write one log line describing what is in front of a stuck character.
local function logStuck(hum, root, wp, params, index, total)
    pcall(function()
        local pos = root.Position
        local flat = Vector3.new(wp.Position.X - pos.X, 0, wp.Position.Z - pos.Z)
        local dir = flat.Magnitude > 0.1 and flat.Unit or root.CFrame.LookVector
        local parts = {}
        local function probe(label, height)
            local hit = workspace:Raycast(pos + Vector3.new(0, height, 0), dir * 4, params)
            if hit then
                local inst = hit.Instance
                local sizeText = "?"
                pcall(function()
                    sizeText = string.format("%.1fx%.1fx%.1f", inst.Size.X, inst.Size.Y, inst.Size.Z)
                end)
                table.insert(parts, string.format("%s=%s/%s cc=%s size=%s d=%.1f", label,
                    inst.Parent and inst.Parent.Name or "?", inst.Name,
                    tostring(inst.CanCollide), sizeText, hit.Distance))
            else
                table.insert(parts, label .. "=clear")
            end
        end
        probe("foot", -2.2); probe("knee", -1); probe("chest", 1); probe("head", 2.5)
        local down = workspace:Raycast(pos + dir * 3, Vector3.new(0, -8, 0), params)
        table.insert(parts, "ground-ahead=" .. (down
            and string.format("dY=%.1f", down.Position.Y - (pos.Y - 3)) or "NONE(gap?)"))
        local state = (tostring(hum:GetState()):gsub("Enum%.HumanoidStateType%.", ""))
        warn(string.format("[Stuck %s] pos=(%.0f,%.0f,%.0f) wp %d/%d dist=%.1f state=%s | %s",
            SCRIPT_VERSION, pos.X, pos.Y, pos.Z, index, total, flat.Magnitude,
            state, table.concat(parts, ", ")))
        if SHOW_PATH_VISUAL then
            drawDot(pos + Vector3.new(0, 2, 0), Color3.fromRGB(255, 0, 0), 2.2)
        end
    end)
end

-- Fix24: obstacle-avoiding walk toward a point. Probes ahead with raycasts,
-- commits to a detour side (so it doesn't flip back into the obstacle), hops
-- low obstacles, and smooths its heading. Used to squeeze past whatever
-- blocked the route before planning again.
local STEER_LEN, STEER_SIDE_LEN, STEER_SIDE_ANGLE = 8, 5, 25
local STEER_ANGLES = {0, 30, 60, 90, 120, 150}

triggerJump = function(hum)
    if not hum or hum.Health <= 0 or hum.FloorMaterial == Enum.Material.Air then
        return false
    end
    local ok = pcall(function()
        hum.Jump = true
        hum:ChangeState(Enum.HumanoidStateType.Jumping)
    end)
    return ok
end
monitorAuxJump = function(hum,root,referencePos,target,gen,source)
    local before=root.Position
    if not triggerJump(hum) then
        local memory=Navigation.StuckMemory
        if memory and memory.recordEvent then memory.recordEvent("JumpNotTriggered",before,target,source) end
        return false
    end
    task.spawn(function()
        local sawAir=false
        local peakY=before.Y
        local deadline=os.clock()+JUMP_MAX_HOLD_TIME+JUMP_CONFIRM_TIMEOUT
        while os.clock()<deadline and gen==movementGeneration and isCurrentRun()
            and root.Parent and targetIsValid(target) do
            local airborne=hum.FloorMaterial==Enum.Material.Air
            if airborne then sawAir=true; peakY=math.max(peakY,root.Position.Y) end
            if sawAir and not airborne then break end
            task.wait(0.05)
        end
        if gen~=movementGeneration or not root.Parent then return end
        local memory=Navigation.StuckMemory
        if not sawAir then
            if memory and memory.recordEvent then memory.recordEvent("JumpBlocked",before,target,source .. ": jump issued but no airborne state") end
            return
        end
        if hum.FloorMaterial==Enum.Material.Air then
            if memory and memory.recordEvent then
                memory.recordEvent("JumpNoLanding",root.Position,target,source)
                memory.recordEvent("JumpFailed",root.Position,target,source .. ": no landing")
            end
            if memory and memory.recordFailurePoint then memory.recordFailurePoint(root.Position,target,"jump") end
            return
        end
        local after=root.Position
        Navigation.Movement.observeJump(peakY-before.Y)
        if (referencePos-before).Magnitude-(referencePos-after).Magnitude<JUMP_MIN_PROGRESS then
            if memory and memory.recordEvent then
                memory.recordEvent("JumpProgressFailed",after,target,source)
                memory.recordEvent("JumpFailed",after,target,source .. ": no progress")
            end
            if memory and memory.recordFailurePoint then memory.recordFailurePoint(after,target,"jump") end
        end
    end)
    return true
end

-- A steering direction is accepted only when the character-sized corridor is
-- clear and the next samples have supporting ground. This avoids choosing a
-- ray-clear direction that is actually a narrow gap or a drop.
local function steerToward(hum, root, goalPos, gen, target, duration)
    local params = makeRayParams(target)
    local function rotate(v, deg)
        return CFrame.Angles(0, math.rad(deg), 0):VectorToWorldSpace(v)
    end
    local function hitAt(dir, h, len, lateral)
        local side = Vector3.new(-dir.Z, 0, dir.X)
        return workspace:Raycast(
            root.Position + side * (lateral or 0) + Vector3.new(0, h, 0),
            dir * len, params)
    end
    local function groundSupported(dir)
        for _, distance in ipairs({4, 7}) do
            local origin = root.Position + dir * distance + Vector3.new(0, 5, 0)
            local ground = workspace:Raycast(origin, Vector3.new(0, -14, 0), params)
            if not ground then return false end
            local dy = ground.Position.Y - (root.Position.Y - 3)
            if dy < -7 or dy > 3.5 then return false end
        end
        return true
    end
    local function laneClear(dir)
        for _, lateral in ipairs({-1.5, 0, 1.5}) do
            for _, height in ipairs({0, 1.5, 3.0}) do
                if hitAt(dir, height, STEER_LEN, lateral) then return false end
            end
        end
        return groundSupported(dir)
    end
    local function safeJumpAhead(dir)
        local low = hitAt(dir, -1.2, 4, 0)
        local mid = hitAt(dir, 1.0, 4, 0)
        local high = hitAt(dir, 3.0, 4, 0)
        if not low or mid or high then return false end
        return groundSupported(dir)
    end

    local started = os.clock()
    local commitDir, commitUntil, side, sideUntil, heading = nil, 0, nil, 0, nil
    local lastPos, lastProg = root.Position, started
    local trace, lastTracePos = {root.Position}, root.Position

    while os.clock() - started < duration do
        if gen ~= movementGeneration or not isCurrentRun() then return false end
        if not root.Parent or hum.Health <= 0 or not targetIsValid(target) then return false end
        local now = os.clock()
        local to = Vector3.new(goalPos.X - root.Position.X, 0, goalPos.Z - root.Position.Z)
        if (root.Position-lastTracePos).Magnitude > 1.5 then
            table.insert(trace,root.Position); lastTracePos=root.Position
        end
        if to.Magnitude <= 3 then
            if (root.Position-lastTracePos).Magnitude > 0.75 then table.insert(trace,root.Position) end
            return true, trace
        end
        local toDir = to.Unit
        heading = heading or toDir
        if side and now > sideUntil then side = nil end

        local desired, jumpNow
        if commitDir and now < commitUntil and laneClear(commitDir) then
            desired = commitDir
        else
            commitDir = nil
            for _, deg in ipairs(STEER_ANGLES) do
                local sides = (deg == 0) and {1} or (side and {side, -side} or {1, -1})
                for _, sd in ipairs(sides) do
                    local dir = rotate(toDir, deg * sd)
                    if laneClear(dir) then
                        desired = dir
                        if deg ~= 0 then
                            commitDir, commitUntil, side, sideUntil = dir, now + 0.9, sd, now + 2
                        end
                        break
                    elseif deg == 0 and safeJumpAhead(dir) then
                        desired, jumpNow = dir, true
                        break
                    end
                end
                if desired then break end
            end
        end

        -- No safe corridor: do not issue a blind MoveTo into the obstacle.
        if not desired then
            movementStatus = "No safe steering lane; replanning"
            return false, trace
        end

        if jumpNow and hum.FloorMaterial ~= Enum.Material.Air then
            if monitorAuxJump then monitorAuxJump(hum,root,goalPos,target,gen,"steering-obstacle")
            else triggerJump(hum) end
        end

        heading = heading * 0.65 + desired * 0.35
        heading = heading.Magnitude > 0.1 and heading.Unit or desired
        hum:MoveTo(root.Position + heading * 8)

        local horizontalProgress = flatDistance(root.Position, lastPos)
        if horizontalProgress >= 0.8 then
            lastPos, lastProg = root.Position, now
        elseif now - lastProg >= 0.9 then
            -- A recovery jump is permitted only when the forward obstacle is
            -- low, the upper body is clear, and there is ground beyond it.
            if safeJumpAhead(desired) and hum.FloorMaterial ~= Enum.Material.Air then
                if monitorAuxJump then monitorAuxJump(hum,root,goalPos,target,gen,"steering-stall")
                else triggerJump(hum) end
            end
            local sd = -(side or 1)
            side, sideUntil = sd, now + 2
            commitDir, commitUntil = rotate(toDir, 90 * sd), now + 0.8
            lastProg = now
        end
        task.wait(0.1)
    end
    return false
end

-- Fix29: a grounded landing must be near the waypoint or on its outgoing
-- corridor, with forward movement or a vertical gain from the jump origin.
local function jumpLandingConfirmed(route, index, pos, from)
    local wp = route[index]
    if not wp or not from then return false end
    local progress = flatDistance(pos, from) >= JUMP_MIN_PROGRESS
        or pos.Y - from.Y >= 1.5
    if flatDistance(pos, wp.Position) <= JUMP_LANDING_RADIUS
        and math.abs(pos.Y - wp.Position.Y) <= JUMP_LANDING_VERTICAL
        and progress then
        return true
    end

    local nextWp = route[index + 1]
    if nextWp and progress then
        local seg = Vector3.new(nextWp.Position.X - wp.Position.X, 0, nextWp.Position.Z - wp.Position.Z)
        local len = seg.Magnitude
        if len > 0.5 then
            local dir = seg / len
            local offset = Vector3.new(pos.X - wp.Position.X, 0, pos.Z - wp.Position.Z)
            local along = offset:Dot(dir)
            if along >= 0.5 and along <= len + JUMP_LANDING_RADIUS
                and (offset - dir * along).Magnitude <= JUMP_LANDING_RADIUS then
                local t = math.clamp(along / len, 0, 1)
                local expectedY = wp.Position.Y + (nextWp.Position.Y - wp.Position.Y) * t
                if math.abs(pos.Y - expectedY) <= JUMP_LANDING_VERTICAL then return true end
            end
        end
    end
    return false
end

local function followRoute(hum, root, route, gen, target, state, pathObject)
    local params = makeRayParams(target)
    local index = 2
    local lp, lprog = root.Position, os.clock()
    local bestWaypointDistance = #route >= 2 and (root.Position - route[2].Position).Magnitude or math.huge
    local tier, side = 0, 1
    local lhc = 0
    local jumpIndex, jumpStartedAt, jumpSawAir = nil, 0, false
    local jumpCompleted, jumpAttempts = false, 0
    local jumpFrom, jumpAirAt, jumpNextAttemptAt = nil, 0, 0
    local jumpPeakY = 0
    local jumpIssued = false
    local blockedIndex, blockedConnections = nil, {}

    local function watchPath(path, offset)
        local ok, signal = pcall(function() return path and path.Blocked end)
        if not ok or not signal then return end
        local connected, connection = pcall(function()
            return signal:Connect(function(localIndex)
                if type(localIndex) ~= "number" then return end
                local globalIndex = offset + localIndex
                if globalIndex >= index then blockedIndex = globalIndex end
            end)
        end)
        if connected and connection then table.insert(blockedConnections, connection) end
    end
    -- Native Roblox Path objects are Instances and do not expose .chained.
    -- Only our own synthetic chained-route descriptor is a Lua table.
    local isChainedDescriptor = type(pathObject) == "table"
        and rawget(pathObject, "chained") == true
    if isChainedDescriptor then
        for _, segment in ipairs(pathObject.segments or {}) do
            watchPath(segment.path, segment.offset)
        end
    else
        watchPath(pathObject, 0)
    end

    local function finish(ok, reason)
        for _, connection in ipairs(blockedConnections) do
            pcall(function() connection:Disconnect() end)
        end
        table.clear(blockedConnections)
        return ok, reason
    end

    if #route < 2 then return finish(true, "End") end
    local function aim(i)
        if i ~= index then
            index = i
            jumpIndex, jumpStartedAt, jumpSawAir = nil, 0, false
            jumpCompleted, jumpAttempts = false, 0
            jumpFrom, jumpAirAt, jumpNextAttemptAt = nil, 0, 0
            jumpPeakY = 0
            jumpIssued = false
            bestWaypointDistance = route[i] and (root.Position - route[i].Position).Magnitude or math.huge
            lp, lprog, tier = root.Position, os.clock(), 0
        end
        state.index = i
    end

    local function reachedWaypoint(i, p)
        local w = route[i]
        local speed = math.max(Navigation.Movement.refresh(hum).speed, 8)
        local reach = math.max(WAYPOINT_REACHED_DISTANCE, speed * 0.12)
        if i == #route then reach = math.min(reach, math.max(2.5, TARGET_REACHED_DISTANCE * 0.4)) end
        local ht = (i == #route) and 5 or 8
        local dy = math.abs(p.Y - w.Position.Y)
        local f = flatDistance(p, w.Position)
        if f <= reach and dy <= ht then return true end
        local pv = route[i - 1].Position
        local seg = Vector3.new(w.Position.X - pv.X, 0, w.Position.Z - pv.Z)
        local sl = seg.Magnitude
        if sl > 1 then
            local along = Vector3.new(p.X - pv.X, 0, p.Z - pv.Z):Dot(seg / sl)
            if along >= sl and f <= reach + 1.5 and dy <= ht then return true end
        end
        return false
    end

    local function safeRecoveryJump(wp, pos)
        local profile = Navigation.Movement.refresh(hum)
        local to = Vector3.new(wp.Position.X - pos.X, 0, wp.Position.Z - pos.Z)
        if to.Magnitude < 0.1 or to.Magnitude > profile.jumpPreparationDistance + 8 then return false end
        local dir = to.Unit
        local low = workspace:Raycast(pos + Vector3.new(0, -1.2, 0), dir * 4, params)
        local mid = workspace:Raycast(pos + Vector3.new(0, 1.0, 0), dir * 4, params)
        local high = workspace:Raycast(pos + Vector3.new(0, 3.0, 0), dir * 4, params)
        if not low or mid or high then return false end
        local landing = workspace:Raycast(
            pos + dir * 5 + Vector3.new(0, 5, 0), Vector3.new(0, -14, 0), params)
        return landing ~= nil and landing.Position.Y >= pos.Y - 7
            and landing.Position.Y <= pos.Y + 3.5
    end
    local recoveryJumpPending = false
    local function attemptRecoveryJump(wp, pos, source)
        if recoveryJumpPending or not wp or hum.FloorMaterial == Enum.Material.Air then return false end
        local before = pos
        local issued = triggerJump(hum)
        if not issued then
            local memory = Navigation.StuckMemory
            if memory and memory.recordEvent then
                memory.recordEvent("JumpNotTriggered",pos,target,tostring(source or "recovery"))
            end
            return false
        end
        recoveryJumpPending = true
        task.spawn(function()
            local sawAir = false
            local deadline = os.clock() + JUMP_MAX_HOLD_TIME + JUMP_CONFIRM_TIMEOUT
            while os.clock() < deadline and gen == movementGeneration and isCurrentRun()
                and root.Parent and targetIsValid(target) do
                local airborne = hum.FloorMaterial == Enum.Material.Air
                if airborne then sawAir = true end
                if sawAir and not airborne then break end
                task.wait(0.05)
            end
            recoveryJumpPending = false
            if gen ~= movementGeneration or not root.Parent then return end
            local memory = Navigation.StuckMemory
            if not sawAir then
                if memory and memory.recordEvent then
                    memory.recordEvent("JumpBlocked",before,target,tostring(source or "recovery") .. ": jump issued but no airborne state")
                end
                return
            end
            if hum.FloorMaterial == Enum.Material.Air then
                if memory and memory.recordEvent then
                    memory.recordEvent("JumpNoLanding",root.Position,target,tostring(source or "recovery"))
                    memory.recordEvent("JumpFailed",root.Position,target,"recovery jump did not land")
                end
                return
            end
            local beforeDistance = (wp.Position-before).Magnitude
            local afterDistance = (wp.Position-root.Position).Magnitude
            if beforeDistance-afterDistance < JUMP_MIN_PROGRESS then
                if memory and memory.recordEvent then
                    memory.recordEvent("JumpProgressFailed",root.Position,target,tostring(source or "recovery"))
                    memory.recordEvent("JumpFailed",root.Position,target,"landed without waypoint progress")
                end
                if memory and memory.recordFailurePoint then memory.recordFailurePoint(root.Position,target,"jump") end
            end
        end)
        return true
    end

    aim(2)
    while index <= #route do
        if gen ~= movementGeneration then return finish(false, "Cancelled") end
        if not isCurrentRun() then return finish(false, "Cancelled") end
        if not root.Parent or hum.Health <= 0 then return finish(false, "Character unavailable") end
        if not targetIsValid(target) then return finish(false, "Target lost") end
        if blockedIndex and blockedIndex >= index then return finish(false, "Path blocked") end
        if state.plannedFor and (target.Position - state.plannedFor).Magnitude > TARGET_REPATH_DISTANCE then
            return finish(false, "Target moved")
        end

        local now = os.clock()
        local pos = root.Position
        local wp = route[index]

        if wp.Action == Enum.PathWaypointAction.Jump and not jumpCompleted then
            local wf = flatDistance(pos, wp.Position)
            local movementProfile = Navigation.Movement.refresh(hum)
            local jumpPreparationDistance = movementProfile.jumpPreparationDistance
            if jumpIndex ~= index and (wf <= jumpPreparationDistance or reachedWaypoint(index, pos)) then
                jumpIndex, jumpStartedAt, jumpSawAir = index, now, false
                jumpAttempts, jumpNextAttemptAt = 0, 0
                jumpFrom, jumpAirAt = nil, 0
                jumpIssued = false
            end
            if jumpIndex == index then
                if jumpIssued and hum.FloorMaterial == Enum.Material.Air then
                    jumpPeakY = math.max(jumpPeakY, pos.Y)
                    if not jumpSawAir then jumpSawAir, jumpAirAt = true, now end
                    if now - jumpAirAt >= JUMP_MAX_HOLD_TIME then
                        return finish(false, "Jump failed")
                    end
                elseif jumpSawAir then
                    if jumpFrom then Navigation.Movement.observeJump(jumpPeakY - jumpFrom.Y) end
                    if jumpLandingConfirmed(route, index, pos, jumpFrom) then
                        jumpCompleted = true
                    else
                        local memory = Navigation.StuckMemory
                        if memory and memory.recordEvent then
                            local kind = pos.Y < wp.Position.Y - JUMP_LANDING_VERTICAL
                                and "JumpInsufficientHeight" or "JumpLandingFailed"
                            memory.recordEvent(kind,pos,target,
                                "waypoint=" .. tostring(index) .. "; attempt=" .. tostring(jumpAttempts))
                        end
                        if jumpAttempts >= JUMP_MAX_ATTEMPTS then
                            return finish(false, "Jump failed")
                        end
                        jumpSawAir, jumpAirAt = false, 0
                        jumpNextAttemptAt = now + JUMP_RETRY_INTERVAL
                    end
                elseif jumpAttempts > 0 and now - jumpStartedAt >= JUMP_CONFIRM_TIMEOUT then
                    if jumpIssued then
                        local memory = Navigation.StuckMemory
                        if memory and memory.recordEvent then
                            memory.recordEvent("JumpBlocked",pos,target,
                                "waypoint=" .. tostring(index) .. "; no airborne transition; attempt=" .. tostring(jumpAttempts))
                        end
                    end
                    if jumpAttempts >= JUMP_MAX_ATTEMPTS then return finish(false, "Jump failed") end
                    jumpNextAttemptAt = now
                end

                if not jumpCompleted and not jumpSawAir and hum.FloorMaterial ~= Enum.Material.Air
                    and now >= jumpNextAttemptAt
                    and (jumpAttempts == 0 or now - jumpStartedAt >= JUMP_RETRY_INTERVAL) then
                    jumpAttempts += 1
                    jumpFrom, jumpStartedAt = pos, now
                    jumpPeakY = pos.Y
                    jumpNextAttemptAt = now + JUMP_CONFIRM_TIMEOUT
                    jumpIssued = triggerJump(hum)
                    if not jumpIssued then
                        local memory = Navigation.StuckMemory
                        if memory and memory.recordEvent then
                            memory.recordEvent("JumpNotTriggered",pos,target,
                                "waypoint=" .. tostring(index) .. "; attempt=" .. tostring(jumpAttempts))
                        end
                    end
                end
            end
        end

        -- Ordinary waypoints are skipped in one pass. Jump waypoints require a
        -- confirmed landing, not just proximity or an unrelated airborne cycle.
        local skipped = false
        while index <= #route do
            wp = route[index]
            if wp.Action == Enum.PathWaypointAction.Jump then
                if not jumpCompleted then break end
            elseif not reachedWaypoint(index, pos) then
                break
            end
            skipped = true
            local memorySystem = Navigation.StuckMemory
            if memorySystem and memorySystem.observeTraversal then
                memorySystem.observeTraversal(pos, state)
            end
            if index == #route then return finish(true, "End") end
            aim(index + 1)
        end
        if skipped then lp, lprog, tier = pos, now, 0 end
        if index > #route then return finish(true, "End") end

        wp = route[index]
        hum:MoveTo(wp.Position)

        -- Recovery jumps must not masquerade as the jump instruction for this waypoint.
        if wp.Action ~= Enum.PathWaypointAction.Jump
            and now - lhc >= 0.15 and hum.FloorMaterial ~= Enum.Material.Air then
            lhc = now
            local tw = Vector3.new(wp.Position.X - pos.X, 0, wp.Position.Z - pos.Z)
            if tw.Magnitude > 0.5 then
                local pr = tw.Unit * 3
                local lo = workspace:Raycast(pos + Vector3.new(0, -1.5, 0), pr, params)
                local hi = workspace:Raycast(pos + Vector3.new(0, 1.5, 0), pr, params)
                if lo and not hi and safeRecoveryJump(wp, pos) then attemptRecoveryJump(wp, pos, "obstacle-ahead") end
            end
        end

        local distanceToWaypoint = (pos - wp.Position).Magnitude
        local madeForwardProgress = distanceToWaypoint <= bestWaypointDistance - 0.35
        if madeForwardProgress then
            bestWaypointDistance = distanceToWaypoint
            lp, lprog, tier = pos, now, 0
        else
            local stalled = now - lprog
            local jumpPending = wp.Action == Enum.PathWaypointAction.Jump
                and jumpIndex == index and jumpAttempts > 0 and jumpAttempts < JUMP_MAX_ATTEMPTS
            local safelyAway = distanceToWaypoint > math.max(6, WAYPOINT_REACHED_DISTANCE + 1.5)
            local groundedNow = hum.FloorMaterial ~= Enum.Material.Air
            local obstructionAhead = false
            if safelyAway and groundedNow and wp.Action ~= Enum.PathWaypointAction.Jump then
                local toward = Vector3.new(wp.Position.X - pos.X, 0, wp.Position.Z - pos.Z)
                if toward.Magnitude > 0.5 then
                    local hit = workspace:Raycast(pos + Vector3.new(0, 1.25, 0),
                        toward.Unit * math.min(toward.Magnitude, 7), params)
                    obstructionAhead = hit ~= nil and math.abs(hit.Normal.Y) < 0.65
                end
            end
            if stalled >= 3.0 and safelyAway and groundedNow and not jumpPending
                and (obstructionAhead or stalled >= 4.2) then
                logStuck(hum, root, wp, params, index, #route)
                return finish(false, "Stuck at waypoint")
            elseif stalled >= 1.2 and tier < 2 and wp.Action ~= Enum.PathWaypointAction.Jump then
                tier = 2
                if safeRecoveryJump(wp, pos) and groundedNow then attemptRecoveryJump(wp, pos, "stall-recovery") end
                local tw = Vector3.new(wp.Position.X - pos.X, 0, wp.Position.Z - pos.Z)
                if tw.Magnitude > 0.1 then
                    local dir = tw.Unit
                    local sd = Vector3.new(-dir.Z, 0, dir.X) * side
                    side = -side
                    hum:MoveTo(pos + sd * 4 + dir * 2)
                    task.wait(0.25)
                end
            elseif stalled >= 0.6 and tier < 1 and wp.Action ~= Enum.PathWaypointAction.Jump then
                tier = 1
                if safeRecoveryJump(wp, pos) and groundedNow then attemptRecoveryJump(wp, pos, "stall-recovery") end
            end
        end
        task.wait()
    end
    return finish(true, "End")
end

--==================================================
-- DIAGNOSE
--==================================================
local function runDiagnosis()
    task.spawn(function()
        sflog("INFO", "=== DIAGNOSE " .. SCRIPT_VERSION .. " ===")
        sflog("INFO", string.format("players=%d streaming=%s runId=%d currentEnv=%d active=%s",
            #Players:GetPlayers(), tostring(workspace.StreamingEnabled), RUN_ID,
            runEnv.__SproutFinderRun, tostring(isCurrentRun())))
        sflog("INFO", getCameraDiagnostic())
        local memorySystem = Navigation.StuckMemory
        if memorySystem then
            local total, strong, confidenceSum = #memorySystem.points, 0, 0
            for _, point in ipairs(memorySystem.points) do
                local confidence = memorySystem.effectiveConfidence(point)
                confidenceSum += confidence
                if confidence >= 0.78 then strong += 1 end
            end
            sflog("INFO", string.format(
                "stuckMemory: records=%d highConfidence=%d avgConfidence=%.2f dirty=%s load=%s save=%s file=%s",
                total, strong, total > 0 and confidenceSum / total or 0,
                tostring(memorySystem.dirty), tostring(memorySystem.loadStatus),
                tostring(memorySystem.saveStatus), memorySystem.fileName))
            sflog("INFO", string.format("failedEvents=%d storage=%s",
                #(memorySystem.events or {}), tostring(memorySystem.storageStatus or "see load/save logs")))
        end
        local successful = Navigation.SuccessfulRoutes
        if successful then
            sflog("INFO", string.format("successfulRoutes=%d dirty=%s load=%s save=%s file=%s",
                #successful.routes, tostring(successful.dirty), tostring(successful.loadStatus),
                tostring(successful.saveStatus), successful.fileName))
        end
        local root, hum = getRoot(), getHumanoid()
        if not root or not hum then sflog("WARN", "No character available"); return end
        local tgt = currentTarget
        if not tgt or not targetIsValid(tgt) then
            local el = getEligibleSprouts()
            if #el > 0 then tgt = el[1].instance end
        end
        if not tgt then sflog("WARN", "No target for diagnosis"); return end
        sflog("INFO", string.format("target=%s @ (%.0f,%.0f,%.0f) dist=%.1f",
            getSproutType(tgt), tgt.Position.X, tgt.Position.Y, tgt.Position.Z,
            flatDistance(root.Position, tgt.Position)))
        sflog("INFO", string.format("status=%s floor=%s",
            movementStatus, tostring(hum.FloorMaterial)))
        local movementProfile = Navigation.Movement.refresh(hum)
        sflog("INFO", string.format("movementProfile: speed=%.2f (%s) jumpPower=%.2f (%s) estimatedHeight=%.2f agentJump=%.2f spacing=%.2f",
            movementProfile.speed, tostring(movementProfile.speedSource), movementProfile.jumpPower,
            tostring(movementProfile.jumpSource), movementProfile.jumpHeight,
            movementProfile.agentJumpHeight, movementProfile.waypointSpacing))
        local diagZone = getFieldZoneForSprout(tgt)
        sflog("INFO", string.format("field=%s elevated=%s",
            diagZone and diagZone.name or "unknown",
            tostring(isSproutElevated(tgt, makeRayParams(tgt)))))
        local params = makeRayParams(tgt)
        local refY = tgt.Position.Y
        local refYs = {math.min(tgt.Position.Y, root.Position.Y), tgt.Position.Y}
        for _, r in ipairs({2, 4, 8}) do
            local hit, total = 0, 0
            local mny, mxy = math.huge, -math.huge
            for i = 0, 7 do
                local a = (math.pi*2*i)/8
                local d = Vector3.new(math.cos(a), 0, math.sin(a))
                for _, rad in ipairs({r*0.5, r}) do
                    total += 1
                    local o = tgt.Position + d*rad + Vector3.new(0, 20, 0)
                    local res = workspace:Raycast(o, Vector3.new(0, -60, 0), params)
                    if res then
                        hit += 1
                        mny = math.min(mny, res.Position.Y - refY)
                        mxy = math.max(mxy, res.Position.Y - refY)
                    end
                end
            end
            if hit > 0 then
                sflog("INFO", string.format("probe %dm: %d/%d hit dY[%.1f..%.1f]",
                    r, hit, total, mny, mxy))
            else
                sflog("WARN", string.format("probe %dm: 0/%d hit", r, total))
            end
        end
        local function tryPath(label, goal, agent)
            local p, err = Navigation.Native.computePath(root.Position, goal, agent)
            local success = p ~= nil
            local wp = success and #p:GetWaypoints() or 0
            sflog(success and "INFO" or "WARN",
                string.format("%s: %s wp=%d", label, success and "Success" or tostring(err), wp))
            return success
        end

        tryPath("center strict", tgt.Position, STRICT_AGENT)
        tryPath("center thin  ", tgt.Position, RELAXED_AGENT)
        tryPath("center tiny  ", tgt.Position, TINY_AGENT)
        local cands = getApproachPositions(tgt.Position, root.Position)
        local tried = 0
        for i, cand in ipairs(cands) do
            if tried >= 3 then break end
            local g = projectToGround(cand, tgt, getCharacter(), refYs, params)
            if g then
                tried += 1
                tryPath(string.format("cand%d strict", i), g, STRICT_AGENT)
                tryPath(string.format("cand%d thin  ", i), g, RELAXED_AGENT)
                tryPath(string.format("cand%d tiny  ", i), g, TINY_AGENT)
            end
        end
        sflog("INFO", "=== END DIAGNOSE ===")
    end)
end

--==================================================
-- MOVEMENT CONTROLLER
--==================================================
--==================================================
-- STUCK MEMORY (Fix38 learning architecture)
--==================================================
-- Stalls are recorded at an estimated obstruction location. Confidence-weighted
-- scoring influences candidate and route selection; only strong records request
-- an optional bypass. Client-created PathfindingModifier blockers are disabled.
local STUCK_MERGE_RADIUS = 5.5
local STUCK_MERGE_VERTICAL = 3.5
local STUCK_AVOID_RADIUS = 5
local STUCK_BYPASS_OFFSET = 10

-- Records never expire. Their influence decays with age and successful traversal.
local StuckMemory = {
    fileName = FAILED_MEMORY_DIR .. "/StuckMemory_" .. tostring(PlaceId) .. ".json",
    backupFileName = FAILED_MEMORY_DIR .. "/StuckMemory_" .. tostring(PlaceId) .. ".bak",
    legacyFileName = "SproutFinder_StuckMemory_" .. tostring(PlaceId) .. ".json",
    legacyBackupFileName = "SproutFinder_StuckMemory_" .. tostring(PlaceId) .. ".bak.json",
    saveDelay = 2.5, dirty = false, saveScheduled = false, points = {}, events = {},
    index = {}, cellSizeXZ = 32, cellSizeY = 16,
    loadStatus = "Not loaded", saveStatus = "Not saved",
}
Navigation.StuckMemory = StuckMemory

function StuckMemory.isFiniteNumber(value)
    return type(value) == "number" and value == value
        and value ~= math.huge and value ~= -math.huge
end
function StuckMemory.getTargetKey(target)
    if not target then return "Unknown" end
    local name, field, kind = "Unknown", "Unknown", "Unknown"
    pcall(function() name = target.Name end)
    pcall(function() field = getSproutField(target.Position) end)
    pcall(function() kind = getSproutType(target) end)
    return tostring(kind) .. "|" .. tostring(field) .. "|" .. tostring(name)
end
function StuckMemory.effectiveConfidence(point, now)
    local confidence = math.clamp(tonumber(point.confidence) or 0.25, 0.001, 0.98)
    local age = math.max(0, (now or os.time()) - (tonumber(point.time) or os.time()))
    -- A 60-day decay time constant changes route influence only; records remain.
    return math.max(0.001, confidence * math.exp(-age / (60 * 86400)))
end
function StuckMemory.cellKey(x, y, z)
    return tostring(math.floor(x / StuckMemory.cellSizeXZ)) .. ":"
        .. tostring(math.floor(y / StuckMemory.cellSizeY)) .. ":"
        .. tostring(math.floor(z / StuckMemory.cellSizeXZ))
end
function StuckMemory.rebuildIndex()
    local index = {}
    for _, point in ipairs(StuckMemory.points) do
        if point and typeof(point.pos) == "Vector3" then
            local pos = point.pos
            local key = StuckMemory.cellKey(pos.X, pos.Y, pos.Z)
            index[key] = index[key] or {}
            table.insert(index[key], point)
        end
    end
    StuckMemory.index = index
end
function StuckMemory.eachNearby(pos, callback)
    if typeof(pos) ~= "Vector3" or type(callback) ~= "function" then return false end
    local cx=math.floor(pos.X/StuckMemory.cellSizeXZ)
    local cy=math.floor(pos.Y/StuckMemory.cellSizeY)
    local cz=math.floor(pos.Z/StuckMemory.cellSizeXZ)
    for x=cx-1,cx+1 do
        for y=cy-1,cy+1 do
            for z=cz-1,cz+1 do
                local bucket=StuckMemory.index[StuckMemory.cellKey(
                    x*StuckMemory.cellSizeXZ,y*StuckMemory.cellSizeY,z*StuckMemory.cellSizeXZ)]
                if bucket then
                    for _,point in ipairs(bucket) do
                        if callback(point) == true then return true end
                    end
                end
            end
        end
    end
    return false
end
function StuckMemory.encode(points)
    local records = {}
    for i = 1, #points do
        local point = points[i]
        if point and typeof(point.pos) == "Vector3"
            and StuckMemory.isFiniteNumber(point.time)
            and StuckMemory.isFiniteNumber(point.count) then
            local sides = type(point.sideFailures) == "table" and point.sideFailures or {}
            local function sideRecord(v)
                v = type(v) == "table" and v or {}
                return {count = math.clamp(tonumber(v.count) or 0, 0, 1000),
                    time = StuckMemory.isFiniteNumber(v.time) and v.time or 0}
            end
            table.insert(records, {
                x=point.pos.X, y=point.pos.Y, z=point.pos.Z,
                count=math.clamp(math.floor(point.count),1,1000000),
                failures=math.clamp(math.floor(tonumber(point.failures) or point.count),1,1000000),
                successes=math.clamp(math.floor(tonumber(point.successes) or 0),0,1000000),
                confidence=math.clamp(tonumber(point.confidence) or 0.25,0.001,0.98),
                time=point.time, lastSuccess=tonumber(point.lastSuccess) or 0,
                targetKey=type(point.targetKey)=="string" and point.targetKey or "Unknown",
                observationKind=type(point.observationKind)=="string" and point.observationKind or "stall",
                field=type(point.field)=="string" and point.field or "Unknown_Field",
                sideFailures={left=sideRecord(sides.left),right=sideRecord(sides.right)},
                lastBypassSide=point.lastBypassSide == 1 and 1 or (point.lastBypassSide == -1 and -1 or 0),
            })
        end
    end
    local events = {}
    for i = 1, #(StuckMemory.events or {}) do
        local event = StuckMemory.events[i]
        if type(event) == "table" and typeof(event.pos) == "Vector3" then
            table.insert(events, {kind=tostring(event.kind or "NavigationFailure"),
                x=event.pos.X,y=event.pos.Y,z=event.pos.Z,
                tx=tonumber(event.tx) or 0,ty=tonumber(event.ty) or 0,tz=tonumber(event.tz) or 0,
                time=tonumber(event.time) or os.time(),count=math.clamp(math.floor(tonumber(event.count) or 1),1,1000000),
                targetKey=tostring(event.targetKey or "Unknown"),detail=tostring(event.detail or ""),
                grounded=event.grounded == true, humanoidState=tostring(event.humanoidState or "Unknown"),
                dx=tonumber(event.dx) or 0,dy=tonumber(event.dy) or 0,dz=tonumber(event.dz) or 0,
                attempt=math.max(0,math.floor(tonumber(event.attempt) or 0)),
                field=type(event.field)=="string" and event.field or "Unknown_Field"})
        end
    end
    return HttpService:JSONEncode({version=5,placeId=PlaceId,savedAt=os.time(),points=records,events=events})
end
function StuckMemory.flushFieldShards()
    if type(writefileFunction) ~= "function" then return false end
    local groups = {}
    for _, point in ipairs(StuckMemory.points) do
        local field = type(point.field)=="string" and point.field or "Unknown_Field"
        groups[field] = groups[field] or {points={},events={}}
        table.insert(groups[field].points, point)
    end
    for _, event in ipairs(StuckMemory.events or {}) do
        local field = type(event.field)=="string" and event.field or "Unknown_Field"
        groups[field] = groups[field] or {points={},events={}}
        table.insert(groups[field].events,event)
    end
    for field, group in pairs(groups) do
        local records = {}
        for _, point in ipairs(group.points) do
            if typeof(point.pos)=="Vector3" then
                table.insert(records,{x=point.pos.X,y=point.pos.Y,z=point.pos.Z,
                    count=point.count or 1,failures=point.failures or point.count or 1,
                    successes=point.successes or 0,confidence=point.confidence or 0.25,
                    time=point.time or os.time(),lastSuccess=point.lastSuccess or 0,
                    targetKey=point.targetKey or "Unknown",observationKind=point.observationKind or "stall",
                    field=field,sideFailures=point.sideFailures or {},lastBypassSide=point.lastBypassSide or 0})
            end
        end
        local events = {}
        for _, event in ipairs(group.events) do
            if typeof(event.pos)=="Vector3" then
                table.insert(events,{kind=event.kind,x=event.pos.X,y=event.pos.Y,z=event.pos.Z,
                    tx=event.tx or 0,ty=event.ty or 0,tz=event.tz or 0,time=event.time or os.time(),
                    count=event.count or 1,targetKey=event.targetKey or "Unknown",detail=event.detail or "",
                    grounded=event.grounded==true,humanoidState=event.humanoidState or "Unknown",
                    dx=event.dx or 0,dy=event.dy or 0,dz=event.dz or 0,attempt=event.attempt or 0,field=field})
            end
        end
        local encoded = HttpService:JSONEncode({version=5,placeId=PlaceId,field=field,
            savedAt=os.time(),points=records,events=events})
        local file = FAILED_MEMORY_DIR .. "/" .. fieldFileToken(field) .. "_" .. tostring(PlaceId) .. ".json"
        local backup = file .. ".bak"
        local ok = pcall(function()
            local exists=false
            if type(isfileFunction)=="function" then exists=isfileFunction(file)==true end
            if exists and type(readfileFunction)=="function" then
                local old=readfileFunction(file)
                local valid=false
                pcall(function() local d=HttpService:JSONDecode(old); valid=type(d)=="table" and d.placeId==PlaceId and type(d.points)=="table" end)
                if valid then writefileFunction(backup,old) end
            end
            writefileFunction(file,encoded)
            if type(readfileFunction)=="function" and readfileFunction(file)~=encoded then error("field shard read-back mismatch") end
        end)
        if not ok then warn("[Stuck Memory] Field shard save failed:",field) end
    end
    return true
end

function StuckMemory.flush()
    if not StuckMemory.dirty then return false end
    if type(writefileFunction) ~= "function" then StuckMemory.saveStatus="writefile unavailable"; return false end
    local foldersOK, foldersErr = ensureMemoryFolders()
    if not foldersOK then
        StuckMemory.saveStatus = "Folder unavailable: " .. tostring(foldersErr)
        warn("[Stuck Memory] Folder creation failed:", foldersErr); return false
    end
    local okEncode, encoded = pcall(StuckMemory.encode, StuckMemory.points)
    if not okEncode then
        StuckMemory.saveStatus = "Encode failed"
        warn("[Stuck Memory] JSON encoding failed:",encoded); return false
    end
    local tempFile = StuckMemory.fileName .. ".tmp"
    local tempOK, tempErr = pcall(function() writefileFunction(tempFile, encoded) end)
    if tempOK and type(readfileFunction) == "function" then
        local verifyOK, verifyData = pcall(function() return readfileFunction(tempFile) end)
        tempOK = verifyOK and verifyData == encoded
        if not tempOK then tempErr = "temporary read-back verification failed" end
    end
    if not tempOK then
        StuckMemory.saveStatus = "Temporary write failed"
        warn("[Stuck Memory] Temporary write failed:", tempErr); return false
    end
    -- Preserve the previous primary only when it is a valid database. Never
    -- replace a known-good backup with corrupt or unreadable primary contents.
    if type(isfileFunction) == "function" and type(readfileFunction) == "function" then
        local exists, oldData = false, nil
        pcall(function() exists = isfileFunction(StuckMemory.fileName) == true end)
        if exists then pcall(function() oldData = readfileFunction(StuckMemory.fileName) end) end
        if type(oldData) == "string" then
            local validOld = false
            pcall(function()
                local decoded = HttpService:JSONDecode(oldData)
                validOld = type(decoded) == "table" and decoded.placeId == PlaceId
                    and type(decoded.points) == "table"
                    and (decoded.version == 1 or decoded.version == 2 or decoded.version == 3 or decoded.version == 4 or decoded.version == 5)
            end)
            if validOld then
                local backupOK = pcall(function() writefileFunction(StuckMemory.backupFileName, oldData) end)
                if backupOK then
                    local verifyOK, verify = pcall(function() return readfileFunction(StuckMemory.backupFileName) end)
                    backupOK = verifyOK and verify == oldData
                end
                if not backupOK then warn("[Stuck Memory] Could not refresh backup; preserving existing backup") end
            end
        end
    end
    local primaryOK, primaryErr = pcall(function() writefileFunction(StuckMemory.fileName, encoded) end)
    if primaryOK and type(readfileFunction) == "function" then
        local verifyOK, verifyData = pcall(function() return readfileFunction(StuckMemory.fileName) end)
        primaryOK = verifyOK and verifyData == encoded
        if not primaryOK then primaryErr = "primary read-back verification failed" end
    end
    if primaryOK then
        StuckMemory.dirty=false
        local shardsOK = StuckMemory.flushFieldShards()
        StuckMemory.saveStatus = (type(readfileFunction) == "function" and "Saved and verified" or "Saved; read-back unavailable")
            .. (shardsOK and "; field shards updated" or "; field shard warning")
        return true
    end
    StuckMemory.saveStatus="Primary save failed"
    warn("[Stuck Memory] Save failed:",primaryErr)
    if not StuckMemory.saveScheduled then
        StuckMemory.saveScheduled=true
        task.delay(5,function()
            StuckMemory.saveScheduled=false
            if StuckMemory.dirty then StuckMemory.flush() end
        end)
    end
    return false
end
function StuckMemory.scheduleSave()
    StuckMemory.dirty=true
    if StuckMemory.saveScheduled then return end
    StuckMemory.saveScheduled=true
    task.delay(StuckMemory.saveDelay,function()
        StuckMemory.saveScheduled=false
        if StuckMemory.dirty then StuckMemory.flush() end
    end)
end
function StuckMemory.save(points)
    if type(points)=="table" then StuckMemory.points=points end
    StuckMemory.scheduleSave()
    return true
end
function StuckMemory.decodeFile(fileName)
    if type(isfileFunction)~="function" or type(readfileFunction)~="function" then return nil,"File API unavailable" end
    local exists=false
    local existsOK=pcall(function() exists=isfileFunction(fileName)==true end)
    if not existsOK or not exists then return nil,"Missing" end
    local ok,data=pcall(function() return HttpService:JSONDecode(readfileFunction(fileName)) end)
    if not ok then return nil,"Invalid JSON" end
    if type(data)~="table" or (data.version~=1 and data.version~=2 and data.version~=3 and data.version~=4 and data.version~=5)
        or data.placeId~=PlaceId or type(data.points)~="table" then return nil,"Invalid schema or PlaceId" end
    return data
end
function StuckMemory.load()
    local data,why=StuckMemory.decodeFile(StuckMemory.fileName)
    if not data then
        local backup,backupWhy=StuckMemory.decodeFile(StuckMemory.backupFileName)
        if backup then
            data=backup
            StuckMemory.loadStatus = "Recovered backup"
            warn("[Stuck Memory] Primary unavailable ("..tostring(why).."); recovered from backup")
        else
            local tempData = StuckMemory.decodeFile(StuckMemory.fileName .. ".tmp")
            if tempData then
                data=tempData
                StuckMemory.loadStatus="Recovered validated temporary file"
                StuckMemory.dirty=true
            end
            -- Recover field-sharded Fix41 databases if the aggregate file is missing/corrupt.
            local shardPoints, shardEvents, shardFound = {}, {}, false
            local shardFields = {"Unknown_Field"}
            for _, zone in ipairs(fieldZones or {}) do table.insert(shardFields, zone.name) end
            if not data then for _, field in ipairs(shardFields) do
                local shardName = FAILED_MEMORY_DIR .. "/" .. fieldFileToken(field) .. "_" .. tostring(PlaceId) .. ".json"
                local shardData, shardWhy = StuckMemory.decodeFile(shardName)
                if not shardData then shardData = StuckMemory.decodeFile(shardName .. ".bak") end
                if shardData then
                    shardFound = true
                    for _, rec in ipairs(shardData.points or {}) do table.insert(shardPoints,rec) end
                    for _, ev in ipairs(shardData.events or {}) do table.insert(shardEvents,ev) end
                end
            end
            end
            if shardFound and not data then
                data = {version=5,placeId=PlaceId,points=shardPoints,events=shardEvents}
                StuckMemory.loadStatus = "Recovered field shards; aggregate migration pending"
                StuckMemory.dirty = true
            end
            -- One-time compatibility migration from the Fix36-Fix40 root files.
            local legacy, legacyWhy = StuckMemory.decodeFile(StuckMemory.legacyFileName)
            if not legacy then legacy = StuckMemory.decodeFile(StuckMemory.legacyBackupFileName) end
            if not data and legacy then
                data = legacy
                StuckMemory.loadStatus = "Loaded legacy; migration pending"
                warn("[Stuck Memory] Loaded legacy memory; it will migrate to the new folder on save")
                StuckMemory.dirty = true
            elseif not data and (why ~= "Missing" or backupWhy ~= "Missing" or legacyWhy ~= "Missing") then
                StuckMemory.loadStatus = "Load failed; source preserved; session-only"
                warn("[Stuck Memory] Existing memory could not be decoded; preserved source files and started session-only")
            end
            if not data then
                if StuckMemory.loadStatus == "Not loaded" then StuckMemory.loadStatus = "No saved memory yet" end
                return {}
            end
        end
    else
        StuckMemory.loadStatus = "Loaded primary"
    end
    local points,now={},os.time()
    for _,record in ipairs(data.points) do
        if type(record)=="table" and StuckMemory.isFiniteNumber(record.x)
            and StuckMemory.isFiniteNumber(record.y) and StuckMemory.isFiniteNumber(record.z)
            and StuckMemory.isFiniteNumber(record.time) and StuckMemory.isFiniteNumber(record.count)
            and record.time<=now+300 then
            local failures=math.clamp(math.floor(tonumber(record.failures) or record.count),1,1000000)
            local sides=type(record.sideFailures)=="table" and record.sideFailures or {}
            local function readSide(v)
                v=type(v)=="table" and v or {}
                return {count=math.clamp(tonumber(v.count) or 0,0,1000),
                    time=StuckMemory.isFiniteNumber(v.time) and v.time or 0}
            end
            table.insert(points,{
                pos=Vector3.new(record.x,record.y,record.z),
                count=math.clamp(math.floor(record.count),1,1000000),failures=failures,
                successes=math.clamp(math.floor(tonumber(record.successes) or 0),0,1000000),
                confidence=math.clamp(tonumber(record.confidence)
                    or (data.version == 1 and 0.30 or math.min(0.85,0.25+failures*0.12)),0.001,0.98),
                time=record.time,lastSuccess=tonumber(record.lastSuccess) or 0,
                targetKey=type(record.targetKey)=="string" and record.targetKey or "Unknown",
                observationKind=type(record.observationKind)=="string" and record.observationKind
                    or (data.version == 1 and "legacy" or "stall"),
                field=type(record.field)=="string" and record.field or "Unknown_Field",
                sideFailures={left=readSide(sides.left),right=readSide(sides.right)},
                lastBypassSide=record.lastBypassSide == 1 and 1 or (record.lastBypassSide == -1 and -1 or 0),
            })
        end
    end
    local events = {}
    if type(data.events) == "table" then
        for _, event in ipairs(data.events) do
            if type(event) == "table" and StuckMemory.isFiniteNumber(event.x)
                and StuckMemory.isFiniteNumber(event.y) and StuckMemory.isFiniteNumber(event.z)
                and StuckMemory.isFiniteNumber(event.time) then
                table.insert(events,{kind=tostring(event.kind or "NavigationFailure"),
                    pos=Vector3.new(event.x,event.y,event.z),tx=tonumber(event.tx) or 0,
                    ty=tonumber(event.ty) or 0,tz=tonumber(event.tz) or 0,time=event.time,
                    count=math.clamp(math.floor(tonumber(event.count) or 1),1,1000000),
                    targetKey=tostring(event.targetKey or "Unknown"),detail=tostring(event.detail or ""),
                    grounded=event.grounded == true,humanoidState=tostring(event.humanoidState or "Unknown"),
                    dx=tonumber(event.dx) or 0,dy=tonumber(event.dy) or 0,dz=tonumber(event.dz) or 0,
                    attempt=math.max(0,math.floor(tonumber(event.attempt) or 0)),
                    field=type(event.field)=="string" and event.field or "Unknown_Field"})
            end
        end
    end
    StuckMemory.events = events
    return points
end
local memoryFoldersReady, memoryFolderError = ensureMemoryFolders()
StuckMemory.storageStatus = memoryFoldersReady and "Folders ready" or ("Folder creation unavailable: " .. tostring(memoryFolderError))
if type(isfileFunction) ~= "function" or type(readfileFunction) ~= "function" or type(writefileFunction) ~= "function" then
    StuckMemory.storageStatus = StuckMemory.storageStatus .. "; filesystem API incomplete"
end
if not memoryFoldersReady then warn("[Sprout Memory]", StuckMemory.storageStatus) end
StuckMemory.points=StuckMemory.load()
StuckMemory.rebuildIndex()
if StuckMemory.dirty then StuckMemory.scheduleSave() end

local SuccessfulRoutes = {
    fileName = SUCCESS_MEMORY_DIR .. "/SuccessfulRoutes_" .. tostring(PlaceId) .. ".json",
    backupFileName = SUCCESS_MEMORY_DIR .. "/SuccessfulRoutes_" .. tostring(PlaceId) .. ".bak",
    routes = {}, dirty = false, saveScheduled = false, saveDelay = 3,
    loadStatus = "Not loaded", saveStatus = "Not saved",
}
Navigation.SuccessfulRoutes = SuccessfulRoutes
function SuccessfulRoutes.targetKey(target)
    return StuckMemory.getTargetKey(target)
end
function SuccessfulRoutes.load()
    if type(isfileFunction) ~= "function" or type(readfileFunction) ~= "function" then
        SuccessfulRoutes.loadStatus = "File API unavailable"; return {}
    end
    local function read(name)
        local exists = false
        local okExists = pcall(function() exists = isfileFunction(name) == true end)
        if not okExists or not exists then return nil, "Missing" end
        local ok, data = pcall(function() return HttpService:JSONDecode(readfileFunction(name)) end)
        if not ok or type(data) ~= "table" or (data.version ~= 1 and data.version ~= 2) or data.placeId ~= PlaceId
            or type(data.routes) ~= "table" then return nil, "Invalid JSON/schema" end
        return data
    end
    local data, why = read(SuccessfulRoutes.fileName)
    if not data then
        local backup, backupWhy = read(SuccessfulRoutes.backupFileName)
        if backup then data = backup; SuccessfulRoutes.loadStatus = "Recovered backup"
        else
            local tempData = read(SuccessfulRoutes.fileName .. ".tmp")
            if tempData then
                data=tempData
                SuccessfulRoutes.loadStatus="Recovered validated temporary file"
                SuccessfulRoutes.dirty=true
            end
            local shardRoutes, shardFound = {}, false
            local shardFields = {"Unknown_Field"}
            for _, zone in ipairs(fieldZones or {}) do table.insert(shardFields,zone.name) end
            if not data then for _, field in ipairs(shardFields) do
                local shardName=SUCCESS_MEMORY_DIR .. "/" .. fieldFileToken(field) .. "_" .. tostring(PlaceId) .. ".json"
                local shard=read(shardName)
                if not shard then shard=read(shardName .. ".bak") end
                if shard then
                    shardFound=true
                    for _, route in ipairs(shard.routes or {}) do table.insert(shardRoutes,route) end
                end
            end
            end
            if shardFound and not data then
                data={version=2,placeId=PlaceId,routes=shardRoutes}
                SuccessfulRoutes.loadStatus="Recovered field shards; aggregate migration pending"
                SuccessfulRoutes.dirty=true
            elseif not data then
                SuccessfulRoutes.loadStatus = (why == "Missing" and backupWhy == "Missing")
                    and "No saved routes yet" or "Load failed; source preserved"
                return {}
            end
        end
    else SuccessfulRoutes.loadStatus = "Loaded" end
    local routes = {}
    for _, route in ipairs(data.routes) do
        if type(route) == "table" and type(route.points) == "table" and #route.points >= 2
            and type(route.targetKey) == "string" then
            local points, jumpIndices = {}, {}
            for index, point in ipairs(route.points) do
                if type(point) == "table" and StuckMemory.isFiniteNumber(point.x)
                    and StuckMemory.isFiniteNumber(point.y) and StuckMemory.isFiniteNumber(point.z) then
                    table.insert(points, Vector3.new(point.x,point.y,point.z))
                    if point.jump == true then table.insert(jumpIndices, #points) end
                end
            end
            if #points >= 2 then
                local obstacles={}
                for _, obstacle in ipairs(type(route.obstacles)=="table" and route.obstacles or {}) do
                    if type(obstacle)=="table" and StuckMemory.isFiniteNumber(obstacle.x)
                        and StuckMemory.isFiniteNumber(obstacle.y) and StuckMemory.isFiniteNumber(obstacle.z) then
                        table.insert(obstacles,{pos=Vector3.new(obstacle.x,obstacle.y,obstacle.z),
                            kind=tostring(obstacle.kind or "observed")})
                    end
                end
                table.insert(routes,{targetKey=route.targetKey,target=Vector3.new(
                    tonumber(route.tx) or points[#points].X,tonumber(route.ty) or points[#points].Y,
                    tonumber(route.tz) or points[#points].Z),points=points,
                    distance=tonumber(route.distance) or 0,jumpIndices=jumpIndices,
                    successes=math.max(1,tonumber(route.successes) or 1),
                    time=tonumber(route.time) or 0,routeType=tostring(route.routeType or "unknown"),
                    obstacles=obstacles,field=type(route.field)=="string" and route.field or "Unknown_Field"})
            end
        end
    end
    return routes
end
function SuccessfulRoutes.encode()
    local out = {}
    for _, route in ipairs(SuccessfulRoutes.routes) do
        local points = {}
        for index, pos in ipairs(route.points or {}) do
            if typeof(pos) == "Vector3" then
                local isJump = false
                for _, jumpIndex in ipairs(route.jumpIndices or {}) do
                    if jumpIndex == index then isJump = true; break end
                end
                table.insert(points,{x=pos.X,y=pos.Y,z=pos.Z,jump=isJump})
            end
        end
        if #points >= 2 then
            local obstacles={}
            for _, obstacle in ipairs(route.obstacles or {}) do
                if type(obstacle)=="table" and typeof(obstacle.pos)=="Vector3" then
                    table.insert(obstacles,{x=obstacle.pos.X,y=obstacle.pos.Y,z=obstacle.pos.Z,
                        kind=tostring(obstacle.kind or "observed")})
                end
            end
            table.insert(out,{targetKey=route.targetKey,tx=route.target.X,
                ty=route.target.Y,tz=route.target.Z,points=points,distance=route.distance,
                successes=route.successes,time=route.time,routeType=route.routeType,
                completed=true,obstacles=obstacles,field=type(route.field)=="string" and route.field or "Unknown_Field"})
        end
    end
    return HttpService:JSONEncode({version=2,placeId=PlaceId,savedAt=os.time(),routes=out})
end
function SuccessfulRoutes.flushFieldShards()
    if type(writefileFunction) ~= "function" then return false end
    local groups = {}
    for _, route in ipairs(SuccessfulRoutes.routes) do
        local field = type(route.field)=="string" and route.field or "Unknown_Field"
        groups[field] = groups[field] or {}
        table.insert(groups[field],route)
    end
    for field, routes in pairs(groups) do
        local out = {}
        for _, route in ipairs(routes) do
            local points = {}
            local jumpSet = {}
            for _, index in ipairs(route.jumpIndices or {}) do jumpSet[index]=true end
            for index, pos in ipairs(route.points or {}) do
                if typeof(pos)=="Vector3" then
                    table.insert(points,{x=pos.X,y=pos.Y,z=pos.Z,jump=jumpSet[index]==true})
                end
            end
            if #points >= 2 then
                local obstacles={}
                for _, obstacle in ipairs(route.obstacles or {}) do
                    if type(obstacle)=="table" and typeof(obstacle.pos)=="Vector3" then
                        table.insert(obstacles,{x=obstacle.pos.X,y=obstacle.pos.Y,z=obstacle.pos.Z,
                            kind=tostring(obstacle.kind or "observed")})
                    end
                end
                table.insert(out,{targetKey=route.targetKey,tx=route.target.X,ty=route.target.Y,tz=route.target.Z,
                    points=points,distance=route.distance,successes=route.successes,time=route.time,
                    routeType=route.routeType,completed=true,obstacles=obstacles,field=field})
            end
        end
        local encoded=HttpService:JSONEncode({version=2,placeId=PlaceId,field=field,savedAt=os.time(),routes=out})
        local file=SUCCESS_MEMORY_DIR .. "/" .. fieldFileToken(field) .. "_" .. tostring(PlaceId) .. ".json"
        local backup=file .. ".bak"
        local ok=pcall(function()
            local exists=false
            if type(isfileFunction)=="function" then exists=isfileFunction(file)==true end
            if exists and type(readfileFunction)=="function" then
                local old=readfileFunction(file)
                local valid=false
                pcall(function() local d=HttpService:JSONDecode(old); valid=type(d)=="table" and d.placeId==PlaceId and type(d.routes)=="table" end)
                if valid then writefileFunction(backup,old) end
            end
            writefileFunction(file,encoded)
            if type(readfileFunction)=="function" and readfileFunction(file)~=encoded then error("field shard read-back mismatch") end
        end)
        if not ok then warn("[Successful Routes] Field shard save failed:",field) end
    end
    return true
end

function SuccessfulRoutes.flush()
    if not SuccessfulRoutes.dirty then return false end
    if type(writefileFunction) ~= "function" then SuccessfulRoutes.saveStatus="writefile unavailable"; return false end
    local foldersOK, folderErr = ensureMemoryFolders()
    if not foldersOK then
        SuccessfulRoutes.saveStatus="Folder unavailable: " .. tostring(folderErr)
        warn("[Successful Routes] Folder creation failed:",folderErr); return false
    end
    local okEncode, encoded = pcall(SuccessfulRoutes.encode)
    if not okEncode then SuccessfulRoutes.saveStatus="Encode failed"; warn("[Successful Routes] Encode failed:",encoded); return false end
    local tempFile=SuccessfulRoutes.fileName .. ".tmp"
    local tempOK,tempErr=pcall(function() writefileFunction(tempFile,encoded) end)
    if tempOK and type(readfileFunction)=="function" then
        local verifyOK,verify=pcall(function() return readfileFunction(tempFile) end)
        tempOK=verifyOK and verify==encoded
        if not tempOK then tempErr="temporary read-back verification failed" end
    end
    if not tempOK then SuccessfulRoutes.saveStatus="Temporary write failed"; warn("[Successful Routes] Temporary write failed:",tempErr); return false end
    if type(isfileFunction)=="function" and type(readfileFunction)=="function" then
        local exists,oldData=false,nil
        pcall(function() exists=isfileFunction(SuccessfulRoutes.fileName)==true end)
        if exists then pcall(function() oldData=readfileFunction(SuccessfulRoutes.fileName) end) end
        if type(oldData)=="string" then
            local validOld=false
            pcall(function() local decoded=HttpService:JSONDecode(oldData)
                validOld=type(decoded)=="table" and (decoded.version==1 or decoded.version==2) and decoded.placeId==PlaceId and type(decoded.routes)=="table" end)
            if validOld then
                local backupOK=pcall(function() writefileFunction(SuccessfulRoutes.backupFileName,oldData) end)
                if backupOK then local verifyOK,verify=pcall(function() return readfileFunction(SuccessfulRoutes.backupFileName) end); backupOK=verifyOK and verify==oldData end
                if not backupOK then warn("[Successful Routes] Could not refresh backup; preserving existing backup") end
            end
        end
    end
    local ok,err=pcall(function() writefileFunction(SuccessfulRoutes.fileName,encoded) end)
    if ok and type(readfileFunction)=="function" then
        local verifyOK,verify=pcall(function() return readfileFunction(SuccessfulRoutes.fileName) end)
        ok=verifyOK and verify==encoded
        if not ok then err="primary read-back verification failed" end
    end
    if ok then
        SuccessfulRoutes.dirty=false
        local shardsOK=SuccessfulRoutes.flushFieldShards()
        SuccessfulRoutes.saveStatus=(type(readfileFunction) == "function" and "Saved and verified" or "Saved; read-back unavailable")
            .. (shardsOK and "; field shards updated" or "; field shard warning")
        return true
    end
    SuccessfulRoutes.saveStatus="Primary save failed"; warn("[Successful Routes] Save failed:",err)
    if not SuccessfulRoutes.saveScheduled then
        SuccessfulRoutes.saveScheduled=true
        task.delay(5,function() SuccessfulRoutes.saveScheduled=false; if SuccessfulRoutes.dirty then SuccessfulRoutes.flush() end end)
    end
    return false
end
function SuccessfulRoutes.scheduleSave()
    SuccessfulRoutes.dirty=true
    if SuccessfulRoutes.saveScheduled then return end
    SuccessfulRoutes.saveScheduled=true
    task.delay(SuccessfulRoutes.saveDelay,function()
        SuccessfulRoutes.saveScheduled=false
        if SuccessfulRoutes.dirty then SuccessfulRoutes.flush() end
    end)
end
function SuccessfulRoutes.record(target, startPos, waypointList, routeType)
    if not targetIsValid(target) or typeof(startPos) ~= "Vector3" then return false end
    local points, jumpIndices = {startPos}, {}
    for _, wp in ipairs(waypointList or {}) do
        local pos = typeof(wp) == "Vector3" and wp or (type(wp) == "table" and wp.Position)
        if typeof(pos) == "Vector3" and (pos-points[#points]).Magnitude > 0.5 then
            table.insert(points,pos)
            if type(wp) == "table" and wp.Action == Enum.PathWaypointAction.Jump then
                table.insert(jumpIndices,#points)
            end
        end
    end
    local targetPos = target.Position
    if (targetPos-points[#points]).Magnitude > 0.5 then table.insert(points,targetPos) end
    if #points < 2 then return false end
    local distance = 0
    for i=2,#points do distance += (points[i]-points[i-1]).Magnitude end
    local key = SuccessfulRoutes.targetKey(target)
    local obstacles = {}
    for _, memoryPoint in ipairs(StuckMemory.points) do
        if memoryPoint and typeof(memoryPoint.pos)=="Vector3" then
            local nearest=math.huge
            for _, routePoint in ipairs(points) do
                local distanceToRoute=(memoryPoint.pos-routePoint).Magnitude
                if distanceToRoute<nearest then nearest=distanceToRoute end
            end
            if nearest<=5 then
                table.insert(obstacles,{pos=memoryPoint.pos,kind=tostring(memoryPoint.observationKind or "observed")})
            end
        end
    end
    local best
    for _, saved in ipairs(SuccessfulRoutes.routes) do
        if saved.targetKey == key and (saved.target-targetPos).Magnitude <= 18 then
            best=saved; break
        end
    end
    if best then
        best.points=points; best.jumpIndices=jumpIndices; best.target=targetPos; best.distance=distance
        best.successes=math.min(1000000,(best.successes or 1)+1)
        best.time=os.time(); best.routeType=tostring(routeType or "unknown"); best.obstacles=obstacles
        best.field=getMemoryField(targetPos)
    else
        table.insert(SuccessfulRoutes.routes,{targetKey=key,target=targetPos,points=points,jumpIndices=jumpIndices,
            distance=distance,successes=1,time=os.time(),routeType=tostring(routeType or "unknown"),
            obstacles=obstacles,field=getMemoryField(targetPos),completed=true})
    end
    SuccessfulRoutes.scheduleSave()
    return true
end
SuccessfulRoutes.routes = SuccessfulRoutes.load()
if SuccessfulRoutes.dirty then SuccessfulRoutes.scheduleSave() end

-- Build a reusable suffix of a previously successful route. It is accepted only
-- when the target is still nearby, the player is close to the saved corridor,
-- every segment is short enough, and current raycasts find no obvious blocker.
function SuccessfulRoutes.findCandidate(root, target, params)
    if not root or not targetIsValid(target) then return nil end
    local targetPos = target.Position
    local best, bestCost
    for _, saved in ipairs(SuccessfulRoutes.routes) do
        -- The saved target identity may differ: a verified suffix is reusable
        -- when the new sprout is close to that route's endpoint.
        if (saved.field or "Unknown_Field") == getMemoryField(targetPos)
            and (saved.target-targetPos).Magnitude <= 18 then
            local nearestIndex, nearestDistance = nil, math.huge
            for i, point in ipairs(saved.points) do
                local d = (point-root.Position).Magnitude
                if d < nearestDistance then nearestIndex, nearestDistance = i, d end
            end
            if nearestIndex and nearestDistance <= 12 then
                local candidate = {{Position=root.Position,Action=Enum.PathWaypointAction.Walk}}
                local jumpSet = {}
                for _, index in ipairs(saved.jumpIndices or {}) do jumpSet[index]=true end
                for i=nearestIndex+1,#saved.points do
                    table.insert(candidate,{Position=saved.points[i],
                        Action=jumpSet[i] and Enum.PathWaypointAction.Jump or Enum.PathWaypointAction.Walk})
                end
                if #candidate < 2 or (candidate[#candidate].Position-targetPos).Magnitude > 18 then
                    candidate=nil
                end
                if candidate then
                    candidate[#candidate].Position=targetPos
                    local valid, cost = true, 0
                    for i=2,#candidate do
                        local a,b=candidate[i-1].Position,candidate[i].Position
                        local delta=b-a
                        if delta.Magnitude > 45 then valid=false; break end
                        cost += delta.Magnitude
                        if delta.Magnitude > 1 then
                            local hit=workspace:Raycast(a+Vector3.new(0,1.5,0),delta,params)
                            if hit and hit.Distance < delta.Magnitude-1 then valid=false; break end
                        end
                    end
                    if valid then
                        local memoryPenalty = StuckMemory.penaltyForWaypoints(candidate)
                        local reliabilityCredit = math.min(6, math.log(math.max(1, saved.successes or 1) + 1) * 1.5)
                        local score = cost + memoryPenalty - reliabilityCredit
                        if not bestCost or score < bestCost then
                            best,bestCost=candidate,score
                        end
                    end
                end
            end
        end
    end
    return best,bestCost
end

-- Every NoPath/Timeout/failed-jump is retained as an event, even if a fallback
-- subsequently reaches the sprout. Duplicate callbacks in the same short retry
-- burst coalesce into a count instead of flooding the file.
function StuckMemory.recordEvent(kind, pos, target, detail)
    if typeof(pos) ~= "Vector3" then return nil end
    local now = os.time()
    local targetPos = Vector3.zero
    pcall(function() targetPos = target.Position end)
    local key = StuckMemory.getTargetKey(target)
    local hum = getHumanoid()
    local grounded, humanoidState = false, "Unknown"
    if hum then
        pcall(function() grounded = hum.FloorMaterial ~= Enum.Material.Air end)
        pcall(function() humanoidState = tostring(hum:GetState()) end)
    end
    local direction = targetPos - pos
    if direction.Magnitude > 0 then direction = direction.Unit end
    local existing
    for i = #StuckMemory.events, math.max(1, #StuckMemory.events - 40), -1 do
        local event = StuckMemory.events[i]
        if event.kind == kind and event.targetKey == key and now - event.time <= 8
            and (event.pos - pos).Magnitude <= 5 then existing = event; break end
    end
    if existing then
        existing.count = math.min(1000000, (existing.count or 1) + 1)
        existing.time = now
        existing.detail = tostring(detail or existing.detail or "")
        existing.tx,existing.ty,existing.tz=targetPos.X,targetPos.Y,targetPos.Z
        existing.grounded,existing.humanoidState=grounded,humanoidState
        existing.dx,existing.dy,existing.dz=direction.X,direction.Y,direction.Z
        existing.attempt=Navigation.State.attempt or 0
        existing.field=(target and target.Parent and getMemoryField(targetPos)) or getMemoryField(pos)
    else
        existing = {kind=tostring(kind),pos=pos,tx=targetPos.X,ty=targetPos.Y,tz=targetPos.Z,
            time=now,count=1,targetKey=key,detail=tostring(detail or ""),grounded=grounded,
            humanoidState=humanoidState,dx=direction.X,dy=direction.Y,dz=direction.Z,
            attempt=Navigation.State.attempt or 0,
            field=(target and target.Parent and getMemoryField(targetPos)) or getMemoryField(pos)}
        table.insert(StuckMemory.events, existing)
    end
    -- Immediate session learning: the path planner sees this failure before disk I/O.
    local live = Navigation.Recovery.LiveFailures
    local field = (target and target.Parent and getMemoryField(targetPos)) or getMemoryField(pos)
    local cell = string.format("%d:%d:%d:%s:%d:%d:%s", math.floor(pos.X/4), math.floor(pos.Y/3),
        math.floor(pos.Z/4), tostring(kind), math.floor(direction.X*2), math.floor(direction.Z*2), field)
    live[cell] = {pos=pos, kind=tostring(kind), time=os.clock(), count=existing.count or 1,
        targetKey=key, field=field, detail=tostring(detail or "")}
    local liveCount = 0
    for k, item in pairs(live) do
        if os.clock() - (item.time or 0) > Navigation.Recovery.liveFailureTTL then live[k] = nil
        else liveCount += 1 end
    end
    while liveCount > Navigation.Recovery.liveFailureLimit do
        local oldestKey, oldestTime
        for k, item in pairs(live) do
            if not oldestTime or item.time < oldestTime then oldestKey, oldestTime = k, item.time end
        end
        if not oldestKey then break end
        live[oldestKey] = nil; liveCount -= 1
    end
    Navigation.Stats.navigationFailures += 1
    Navigation.Stats.scheduleSave()
    Navigation.Stats.increment("byField", (existing.field or "Unknown_Field"), "navigationFailures")
    Navigation.Stats.increment("bySprout", Navigation.Stats.sproutKey(target), "navigationFailures")
    StuckMemory.scheduleSave()
    return existing
end
function StuckMemory.penaltyAt(pos)
    if typeof(pos)~="Vector3" then return 0 end
    local total,now=0,os.time()
    local queryField=getMemoryField(pos)
    StuckMemory.eachNearby(pos,function(point)
        if (point.field or "Unknown_Field") ~= queryField then return end
        local dx,dz=pos.X-point.pos.X,pos.Z-point.pos.Z
        local horizontal=math.sqrt(dx*dx+dz*dz)
        local vertical=math.abs(pos.Y-point.pos.Y)
        if horizontal<16 and vertical<12 then
            local confidence=StuckMemory.effectiveConfidence(point,now)
            total+=confidence*(1-horizontal/16)*math.max(0.12,1-vertical/12)*28
        end
    end)
    -- Short-lived live failures add an immediate soft penalty. They are not hard
    -- exclusions and expire from route influence without deleting persistent history.
    local liveNow = os.clock()
    for _, event in pairs(Navigation.Recovery.LiveFailures) do
        local age = liveNow - (event.time or 0)
        if age <= Navigation.Recovery.liveFailureTTL and (event.field or "Unknown_Field") == queryField then
            local d = (event.pos - pos).Magnitude
            if d < 7 then
                total += (1 - d/7) * 22 * math.exp(-age/45)
            end
        end
    end
    return math.min(total,90)
end
function StuckMemory.penaltyForWaypoints(waypoints)
    local total=0
    for i=2,#waypoints do
        local a,b=waypoints[i-1].Position,waypoints[i].Position
        local distance=(b-a).Magnitude
        local samples=math.max(1,math.ceil(distance/4))
        for sample=1,samples do
            local point=a:Lerp(b,sample/samples)
            total+=StuckMemory.penaltyAt(point)*(0.45/samples)
        end
    end
    return total
end
function StuckMemory.observeTraversal(pos,routeState)
    if typeof(pos)~="Vector3" then return end
    routeState.memoryObserved=routeState.memoryObserved or {}
    local changed=false
    StuckMemory.eachNearby(pos,function(point)
        if (point.field or "Unknown_Field") == getMemoryField(pos)
            and not routeState.memoryObserved[point] and (point.pos-pos).Magnitude<=3.5 then
            routeState.memoryObserved[point]=true
            point.successes=(point.successes or 0)+1
            point.lastSuccess=os.time()
            point.confidence=math.max(0.001,(point.confidence or 0.25)-0.22)
            changed=true
        end
    end)
    if changed then StuckMemory.scheduleSave() end
end
function StuckMemory.recordBypassFailure(point,side)
    if not point or (side~=1 and side~=-1) then return end
    point.sideFailures=point.sideFailures or {left={count=0,time=0},right={count=0,time=0}}
    local key=side==1 and "left" or "right"
    local entry=point.sideFailures[key] or {count=0,time=0}
    local age=math.max(0,os.time()-(entry.time or 0))
    entry.count=math.min(1000,(entry.count or 0)*math.exp(-age/600)+1)
    entry.time=os.time(); point.sideFailures[key]=entry
    point.lastBypassSide=side
    StuckMemory.scheduleSave()
end
function StuckMemory.recordBypassSuccess(point,side)
    if not point or (side~=1 and side~=-1) then return end
    local key=side==1 and "left" or "right"
    local entry=point.sideFailures and point.sideFailures[key]
    if entry then entry.count=math.max(0,(entry.count or 0)-1) end
    point.lastBypassSide=side
    StuckMemory.scheduleSave()
end
function StuckMemory.chooseBypassSide(point)
    local sides=point and point.sideFailures or {}
    local function cost(side)
        local key=side==1 and "left" or "right"
        local entry=sides[key] or {}
        local age=math.max(0,os.time()-(entry.time or 0))
        return (entry.count or 0)*math.exp(-age/600)
    end
    local left,right=cost(1),cost(-1)
    if math.abs(left-right)<0.05 then
        return point and point.lastBypassSide==1 and -1 or 1
    end
    return left<right and 1 or -1
end

local function clearStuckBlockers()
    -- Remove a legacy folder left behind by an earlier script version.
    local oldFolder = workspace:FindFirstChild("SproutFinderStuckZones")
    if oldFolder then pcall(function() oldFolder:Destroy() end) end
end
local function pruneStuckMemory(stuckPoints)
    local now,changed=os.time(),false
    for i=#stuckPoints,1,-1 do
        local point=stuckPoints[i]
        if type(point)~="table" or typeof(point.pos)~="Vector3"
            or not StuckMemory.isFiniteNumber(point.time) or point.time>now+300 then
            table.remove(stuckPoints,i); changed=true
        end
    end
    if changed then
        StuckMemory.rebuildIndex()
        StuckMemory.scheduleSave()
    end
end
local function estimateStuckLocation(root,waypoint,params)
    if not root or not waypoint then return root and root.Position or Vector3.zero end
    local delta=Vector3.new(waypoint.Position.X-root.Position.X,0,waypoint.Position.Z-root.Position.Z)
    if delta.Magnitude>0.5 then
        local hit=workspace:Raycast(root.Position+Vector3.new(0,1.25,0),
            delta.Unit*math.min(delta.Magnitude,8),params)
        if hit and math.abs(hit.Normal.Y)<0.65 then return hit.Position end
    end
    return root.Position
end
local function rememberStuck(stuckPoints,pos,target,observationKind)
    local now,targetKey=os.time(),StuckMemory.getTargetKey(target)
    local currentField=getMemoryField(pos)
    observationKind = type(observationKind) == "string" and observationKind or "stall"
    local mergedPoint=nil
    StuckMemory.eachNearby(pos,function(point)
        local horizontal=Vector3.new(point.pos.X-pos.X,0,point.pos.Z-pos.Z).Magnitude
        if (point.field or "Unknown_Field")==currentField
            and horizontal<STUCK_MERGE_RADIUS and math.abs(point.pos.Y-pos.Y)<STUCK_MERGE_VERTICAL then
            local failures=(point.failures or point.count or 1)+1
            point.pos=(point.pos*(failures-1)+pos)/failures
            point.count=(point.count or 1)+1; point.failures=failures
            point.confidence=math.min(0.98,(point.confidence or 0.25)
                + (observationKind == "jump" and 0.08 or 0.18))
            point.time=now; point.targetKey=targetKey
            point.field = currentField
            point.observationKind = observationKind
            mergedPoint=point
            return true
        end
    end)
    if mergedPoint then
        StuckMemory.rebuildIndex()
        StuckMemory.scheduleSave()
        return mergedPoint
    end
    local point={pos=pos,count=1,failures=1,successes=0,
        confidence=(observationKind == "jump" and 0.20 or 0.30),time=now,
        lastSuccess=0,targetKey=targetKey,observationKind=observationKind,
        field=currentField,
        sideFailures={left={count=0,time=0},right={count=0,time=0}}}
    table.insert(stuckPoints,point)
    StuckMemory.rebuildIndex()
    StuckMemory.scheduleSave()
    return point
end
StuckMemory.recordFailurePoint = function(pos,target,kind)
    return rememberStuck(StuckMemory.points,pos,target,kind or "stall")
end

local function segmentDistance3D(p, a, b)
    local ab = b - a
    local ap = p - a
    local len2 = ab:Dot(ab)
    local t = len2 > 0 and math.clamp(ap:Dot(ab) / len2, 0, 1) or 0
    local closest = a + ab * t
    return (p - closest).Magnitude, t * math.sqrt(len2)
end

-- Returns a high-confidence remembered failure intersecting this route. Lower-
-- confidence memories affect route scores but do not force a bypass.
local function routeNearStuck(wps, stuckPoints, routeField)
    if not wps or #wps < 2 or #stuckPoints == 0 then return nil end
    routeField = routeField or getMemoryField(wps[#wps].Position)
    local travelled, worst, worstConfidence = 0, nil, 0
    for i = 2, #wps do
        local a,b=wps[i-1].Position,wps[i].Position
        local length=(b-a).Magnitude
        local samples=math.max(1,math.ceil(length/3))
        for sample=1,samples do
            local probe=a:Lerp(b,sample/samples)
            StuckMemory.eachNearby(probe,function(point)
                if (point.field or "Unknown_Field") ~= routeField then return end
                local confidence=StuckMemory.effectiveConfidence(point)
                if confidence>=0.78 then
                    local dist,along=segmentDistance3D(point.pos,a,b)
                    if dist<STUCK_AVOID_RADIUS and travelled+along>3 and confidence>worstConfidence then
                        worst,worstConfidence=point,confidence
                    end
                end
            end)
        end
        travelled+=length
    end
    return worst
end

-- A grounded point sideways of the stall (perpendicular to the way we wanted to go).
local function bypassPoint(stuck, towardPos, side, target, char, refYs, params, stuckPoints)
    if not char then return nil end
    local t = Vector3.new(towardPos.X - stuck.pos.X, 0, towardPos.Z - stuck.pos.Z)
    if t.Magnitude < 1 then return nil end
    t = t.Unit
    local perp = Vector3.new(-t.Z, 0, t.X) * side
    local g = projectToGround(
        stuck.pos + perp * STUCK_BYPASS_OFFSET + t * 3, target, char, refYs, params)
    if not g then return nil end
    local crowded=false
    StuckMemory.eachNearby(g,function(point)
        if point ~= stuck and StuckMemory.effectiveConfidence(point) >= 0.88
            and (point.pos-g).Magnitude < STUCK_AVOID_RADIUS+1 then
            crowded=true
            return true
        end
    end)
    if crowded then return nil end
    return g
end

-- root -> bypass point -> goal. Failed sides are penalized with a decaying score;
-- equal scores alternate. The caller keeps the original route if no bypass works.
local function buildBypassRoute(root, target, goalPoint, stuck, stuckPoints, params)
    if not goalPoint then return nil end
    local char = getCharacter()
    if not char then return nil end
    local refYs = {math.min(target.Position.Y, root.Position.Y), target.Position.Y}
    local first = StuckMemory.chooseBypassSide(stuck)

    local function planSegment(from, to)
        local p = Navigation.Native.computePath(from, to, STRICT_AGENT)
        if not p then p = Navigation.Native.computePath(from, to, RELAXED_AGENT) end
        return p
    end

    for _, side in ipairs({first, -first}) do
        local b = bypassPoint(stuck, goalPoint, side, target, char, refYs, params, stuckPoints)
        if b then
            local p1 = planSegment(root.Position, b)
            if p1 then
                local w1 = p1:GetWaypoints()
                local p2 = planSegment(w1[#w1].Position, goalPoint)
                if p2 then
                    local w2 = p2:GetWaypoints()
                    local merged, segments = {}, {}
                    local function append(p, w)
                        local offset = #merged == 0 and 0 or #merged - 1
                        table.insert(segments, {path = p, offset = offset})
                        for i, wp in ipairs(w) do
                            if #merged == 0 or i > 1 then
                                table.insert(merged, {Position = wp.Position, Action = wp.Action})
                            elseif wp.Action == Enum.PathWaypointAction.Jump then
                                merged[#merged].Action = Enum.PathWaypointAction.Jump
                            end
                        end
                    end
                    append(p1, w1)
                    append(p2, w2)
                    if not routeNearStuck(merged, stuckPoints) then
                        return {chained = true, segments = segments}, merged, goalPoint, side
                    end
                end
            end
        end
        StuckMemory.recordBypassFailure(stuck, side)
        StuckMemory.recordEvent("BypassFailed", root.Position, target, "side=" .. tostring(side))
    end
    return nil
end

local function markNavigationArrival(target)
    Navigation.Stats.navigationSuccesses += 1
    Navigation.Stats.scheduleSave()
    local field=getMemoryField(target.Position)
    local key=StuckMemory.getTargetKey(target)
    Navigation.Stats.increment("byField",field,"navigationSuccesses")
    Navigation.Stats.increment("bySprout",Navigation.Stats.sproutKey(target),"navigationSuccesses")
    Navigation.Farming.state = "BREAKING"
    Navigation.Farming.target = target
    Navigation.Farming.targetField = getMemoryField(target.Position)
    Navigation.Farming.targetStatKey = Navigation.Stats.sproutKey(target)
    Navigation.Farming.reachedAt = os.clock()
    Navigation.Farming.lastStatus = "At sprout; waiting for its normal game break/despawn"
end

local function startMovingTo(target)
    if not targetIsValid(target) then return end
    if not updateHiveOwnership() then movementStatus = "Waiting for hive"; return end
    if currentTarget == target then return end
    pursuitTarget = target
    movementGeneration += 1
    local gen = movementGeneration
    currentTarget, movementStatus = target, "Calculating path"
    Navigation.Farming.state = "NAVIGATING"
    Navigation.Farming.target = target
    Navigation.Farming.lastStatus = "Pursuing selected sprout"
    task.spawn(function()
        local ok, err = xpcall(function()
            local failedGoals, stuckStreak, approachFails = {}, 0, 0
            local replanFailures = 0
            local navigationAttempt = 0
            local wideMode = false -- plan with a bigger margin after repeated stalls
            local stuckPoints = StuckMemory.points -- Fix38: persistent, shared across targets and runs
            clearStuckBlockers()
            local function rememberFailed(goal)
                if goal then table.insert(failedGoals, goal) end
                while #failedGoals > 8 do table.remove(failedGoals, 1) end
            end

            while gen == movementGeneration and isCurrentRun() do
                if not updateHiveOwnership() then movementStatus = "Waiting for hive"; break end
                local hum, root = getHumanoid(), getRoot()
                if not hum or not root or hum.Health <= 0 then movementStatus = "Waiting for character"; break end
                if hum.SeatPart then
                    hum.Sit = false
                    task.wait(0.1)
                end
                if not targetIsValid(target) then movementStatus = "Target lost"; break end
                pruneStuckMemory(stuckPoints)
                if replanFailures >= 8 then
                    warn("[Sprout Movement] Repeated route failures; applying recovery backoff")
                    table.clear(failedGoals)
                    replanFailures = 0
                    task.wait(3.0)
                    if gen ~= movementGeneration then break end
                end

                navigationAttempt += 1
                Navigation.Stats.navigationAttempts += 1
                Navigation.Stats.scheduleSave()
                Navigation.Stats.increment("byField",getMemoryField(target.Position),"navigationAttempts")
                Navigation.Stats.increment("bySprout",Navigation.Stats.sproutKey(target),"navigationAttempts")
                Navigation.State.attempt = navigationAttempt
                local rayParams = makeRayParams(target)
                movementStatus = "Calculating path"
                local tpp = target.Position
                local routeStartPos = root.Position
                Navigation.State.generation = gen
                Navigation.State.activeTarget = target
                local navResult = Navigation.Result.fromLegacy(
                    findApproachPath(root, target, failedGoals, wideMode and WIDE_AGENT or nil,
                        {link = approachFails >= 2})
                )
                Navigation.State.lastResult = navResult
                local path, wps, perr, goal, tried, routeType =
                    navResult.path, navResult.waypoints, navResult.reason,
                    navResult.destination, navResult.tried, navResult.routeType
                if gen ~= movementGeneration then break end
                if not targetIsValid(target) then movementStatus = "Target lost"; break end
                if (target.Position - tpp).Magnitude > TARGET_REPATH_DISTANCE then
                    StuckMemory.recordEvent("Interrupted", root.Position, target,
                        "Target moved while path computation was in progress")
                    path, wps, perr = nil, nil, "Target moved during path computation"
                    movementStatus = "Target moved; discarding stale route"
                end

                -- Record planner failures immediately, before any direct or learned-route
                -- fallback can recover. A later successful arrival does not erase them.
                local plannerFailureKind = nil
                if not path then
                    plannerFailureKind = tostring(perr or "PathFailure")
                    if plannerFailureKind == "NoPath" then
                        StuckMemory.recordEvent("NoPath", root.Position, target,
                            "attempt=" .. tostring(navigationAttempt) .. "; " .. plannerFailureKind)
                    elseif plannerFailureKind == "Timeout" or plannerFailureKind == "ComputeTimeout" then
                        StuckMemory.recordEvent("Timeout", root.Position, target,
                            "attempt=" .. tostring(navigationAttempt) .. "; " .. plannerFailureKind)
                    else
                        StuckMemory.recordEvent("PathFailure:" .. plannerFailureKind, root.Position, target, plannerFailureKind)
                    end
                end

                -- Compare a validated learned route against the newly computed route.
                -- A fresh route wins when shorter; saved routes are only reused when
                -- they are currently valid and offer a lower distance estimate.
                if path and wps and #wps >= 2 then
                    local savedRoute, savedCost = SuccessfulRoutes.findCandidate(root,target,rayParams)
                    if savedRoute then
                        local freshCost = pathLength(wps)
                            + (wps[#wps].Position-target.Position).Magnitude
                            + StuckMemory.penaltyForWaypoints(wps)
                        if freshCost + 1 < savedCost then
                            print(string.format("[Sprout Path %s] fresh route is shorter (%.1f < saved %.1f)",
                                SCRIPT_VERSION,freshCost,savedCost))
                        else
                            wps = savedRoute
                            path = {learned=true} -- synthetic descriptor; no live Path.Blocked signal
                            routeType = "learned-success"
                            print(string.format("[Sprout Path %s] reused validated successful route (%.1f <= fresh %.1f)",
                                SCRIPT_VERSION,savedCost,freshCost))
                        end
                    end
                end

                if not path then
                    local savedRoute, savedCost = SuccessfulRoutes.findCandidate(root,target,rayParams)
                    if savedRoute then
                        wps, path, goal, routeType = savedRoute, {learned=true}, target.Position, "learned-success"
                        print(string.format("[Sprout Path %s] no fresh path; recovered with validated learned route (%.1f studs)",
                            SCRIPT_VERSION,savedCost or 0))
                    end
                end

                -- High-confidence memories may request a bypass; other memories
                -- influence route selection through soft penalties.
                local bypassMemory, bypassSide = nil, nil
                if path and #stuckPoints > 0 and routeType ~= "bypass" then
                    local bad = routeNearStuck(wps, stuckPoints, getMemoryField(target.Position))
                    if bad then
                        local bpath, bwps, bgoal, bside =
                            buildBypassRoute(root, target, goal, bad, stuckPoints, rayParams)
                        if bpath then
                            local originalCost = pathLength(wps) + StuckMemory.penaltyForWaypoints(wps)
                            local bypassCost = pathLength(bwps) + StuckMemory.penaltyForWaypoints(bwps)
                            if bypassCost + 1 < originalCost then
                                path, wps, goal, routeType = bpath, bwps, bgoal or goal, "bypass"
                                bypassMemory, bypassSide = bad, bside
                                print(string.format("[Sprout Path %s] selected lower-cost bypass around memory #%d",
                                    SCRIPT_VERSION, bad.count))
                            else
                                print("[Sprout Path " .. SCRIPT_VERSION ..
                                    "] retained original route; bypass did not improve route score")
                            end
                        else
                            print("[Sprout Path " .. SCRIPT_VERSION ..
                                "] route passes a remembered stall; no bypass found")
                        end
                    end
                end

                if not path then
                    replanFailures += 1
                    movementStatus = "No route (" .. tostring(perr) .. "); retrying"
                    if canDirectApproach(target.Position, root.Position, rayParams) then
                        movementStatus = "Path failed; trying direct approach"
                        local directStart = root.Position
                        local directSucceeded, directTrace = directApproach(target, rayParams, gen)
                        if directSucceeded and isAtSprout(root, target) then
                            SuccessfulRoutes.record(target, directStart, directTrace or {root.Position}, "direct-no-path")
                            markNavigationArrival(target)
                            movementStatus = "Reached target"
                            break
                        else
                            StuckMemory.recordEvent("DirectApproachFailed", root.Position, target, "after " .. tostring(perr))
                        end
                    end
                    -- Infinite Yield's pathfind-follow falls back to a plain MoveTo toward
                    -- the target when ComputeAsync gives no path, then plans again. Do the
                    -- same, but with obstacle steering, so NoPath never leaves us standing still.
                    movementStatus = "No route (" .. tostring(perr) .. "); walking toward Sprout"
                    local steerStart = root.Position
                    local steeringSucceeded, steeringTrace = steerToward(hum, root, target.Position, gen, target, 4)
                    if steeringSucceeded and isAtSprout(root, target) then
                        SuccessfulRoutes.record(target, steerStart, steeringTrace or {root.Position}, "steered-no-path")
                        markNavigationArrival(target)
                        movementStatus = "Reached target"
                        break
                    else
                        StuckMemory.recordEvent("SteeringFailed", root.Position, target,
                            (steeringSucceeded and "steering completed without confirmed arrival; " or "steering failed; ")
                                .. "after " .. tostring(perr))
                    end
                    if gen ~= movementGeneration then break end
                    for _, g in ipairs(tried or {}) do rememberFailed(g) end
                    if replanFailures >= 8 then
                        warn("[Sprout Movement] Repeated planning failures; backing off and resetting local goal exclusions")
                        table.clear(failedGoals); replanFailures = 0
                        task.wait(math.max(PATH_RETRY_DELAY, 3.0))
                    else
                        task.wait(PATH_RETRY_DELAY * math.min(3, 1 + math.floor(replanFailures / 3)))
                    end
                else
                    local route
                    if routeType == "learned-success" then
                        route = wps -- retain the exact validated saved waypoint sequence
                    else
                        route = nudgeRoute(smoothWaypoints(wps, rayParams), rayParams)
                    end
                    drawRoute(route, VIZ_PATH)
                    if DEBUG_PATHING then
                        local len = 0
                        for i = 2, #route do
                            len += (route[i].Position - route[i - 1].Position).Magnitude
                        end
                        print(string.format("[Route %s] kind=%s wp=%d len=%.0f toTarget=%.0f",
                            SCRIPT_VERSION, tostring(routeType or "ring"), #route, len,
                            flatDistance(root.Position, target.Position)))
                    end
                    local state = {index = 2, plannedFor = target.Position,
                        bypassMemory = bypassMemory, bypassSide = bypassSide}
                    movementStatus = "Following path"
                    local followed, reason = followRoute(hum, root, route, gen, target, state, path)
                    if gen ~= movementGeneration then break end

                    if followed and reason == "End" then
                        replanFailures = 0
                        if state.bypassMemory then
                            StuckMemory.recordBypassSuccess(state.bypassMemory, state.bypassSide)
                        end
                        wideMode, stuckStreak = false, 0
                        local moved = (target.Position - tpp).Magnitude
                        local near = flatDistance(root.Position, target.Position)
                        local vertical = math.abs(root.Position.Y - target.Position.Y)
                        local atSprout = near <= DIRECT_ARRIVE_RADIUS
                            and vertical <= DIRECT_ARRIVE_VERTICAL

                        if moved > TARGET_REPATH_DISTANCE then
                            movementStatus = "Target moved; replanning"
                            table.clear(failedGoals)
                            approachFails = 0
                        elseif atSprout then
                            hum:MoveTo(root.Position)
                            SuccessfulRoutes.record(target, routeStartPos, route, routeType)
                            markNavigationArrival(target)
                            movementStatus = "Reached target"
                            break
                        elseif routeType == "cardinal" or routeType == "field" or routeType == "chained"
                            or routeType == "bypass" or routeType == "link"
                            or vertical > ELEVATED_THRESHOLD then
                            -- Route ended at the approach point: close the last
                            -- stretch directly (jumping if the Sprout is elevated).
                            local arrived, directTrace = false, nil
                            if canDirectApproach(target.Position, root.Position, rayParams) then
                                movementStatus = "Direct approach"
                                local directArrived, trace = directApproach(target, rayParams, gen)
                                arrived, directTrace = directArrived, trace
                            end
                            if arrived and isAtSprout(root, target) then
                                local completedRoute = table.clone(route)
                                for _, tracePoint in ipairs(directTrace or {}) do
                                    table.insert(completedRoute,tracePoint)
                                end
                                SuccessfulRoutes.record(target, routeStartPos, completedRoute, routeType .. "+direct")
                                markNavigationArrival(target)
                                movementStatus = "Reached target"
                                break
                            end
                            StuckMemory.recordEvent("DirectApproachFailed", root.Position, target,
                                "routeType=" .. tostring(routeType))
                            -- Didn't make it: mark this side failed so the next
                            -- replan chooses the next-best direction.
                            approachFails += 1
                            replanFailures += 1
                            rememberFailed(goal)
                            if approachFails >= 4 then
                                movementStatus = "Approach failed repeatedly; widening route search"
                                wideMode = true
                            else
                                movementStatus = "Approach incomplete; trying another side"
                            end
                        else
                            movementStatus = near <= TARGET_REACHED_DISTANCE
                                and "Near Sprout but not reached; replanning"
                                or "Approach incomplete; replanning"
                            replanFailures += 1
                            rememberFailed(goal)
                        end
                    elseif not followed then
                        replanFailures += 1
                        local failedWaypoint = route[state.index]
                        if failedWaypoint and typeof(failedWaypoint.Position)=="Vector3" then
                            StuckMemory.recordEvent("FailedWaypoint:" .. tostring(reason), failedWaypoint.Position, target,
                                "routeType=" .. tostring(routeType) .. "; waypoint=" .. tostring(state.index))
                        end
                        StuckMemory.recordEvent("NavigationFailure:" .. tostring(reason), root.Position, target,
                            "routeType=" .. tostring(routeType) .. "; waypoint=" .. tostring(state.index))
                        movementStatus = "Replanning: " .. tostring(reason)
                        if reason == "Target moved" then
                            StuckMemory.recordEvent("Interrupted", root.Position, target, "Target moved during route")
                            movementStatus = "Target moved; replanning"
                            table.clear(failedGoals)
                            approachFails, stuckStreak, wideMode = 0, 0, false
                            replanFailures = 0
                        end
                        if reason == "Path blocked" then
                            local blockedWp = route[state.index]
                            StuckMemory.recordEvent("PathBlocked", blockedWp and blockedWp.Position or root.Position, target,
                                "waypoint=" .. tostring(state.index))
                            local blockedAt = estimateStuckLocation(root, blockedWp, rayParams)
                            if (blockedAt - root.Position).Magnitude >= 1 then
                                rememberStuck(stuckPoints, blockedAt, target, "PathBlocked")
                            end
                        end
                        if reason == "Jump failed" then
                            local failedJumpWaypoint = route[state.index]
                            StuckMemory.recordEvent("JumpFailed", failedJumpWaypoint and failedJumpWaypoint.Position or root.Position, target,
                                "jump waypoint=" .. tostring(state.index))
                            stuckStreak += 1
                            rememberFailed(goal)
                            if stuckStreak >= 2 then wideMode = true end
                            task.wait(PATH_RETRY_DELAY)
                        end
                        if reason == "Stuck at waypoint" then
                            StuckMemory.recordEvent("WaypointStuck", root.Position, target,
                                "waypoint=" .. tostring(state.index))
                            stuckStreak += 1
                            rememberFailed(goal) -- avoid this side next time

                            -- Record the estimated obstruction surface rather than blindly
                            -- storing the character's current root position.
                            local stuckWp = route[state.index]
                            local estimatedPos = estimateStuckLocation(root, stuckWp, rayParams)
                            local hasPhysicalHit = (estimatedPos - root.Position).Magnitude >= 1
                            local sp = hasPhysicalHit and rememberStuck(stuckPoints, estimatedPos, target, "WaypointObstruction") or {
                                pos=root.Position, count=1, confidence=0.05,
                                sideFailures={left={count=0,time=0},right={count=0,time=0}}, lastBypassSide=0
                            }
                            if routeType == "bypass" and state.bypassMemory then
                                StuckMemory.recordBypassFailure(state.bypassMemory, state.bypassSide)
                            end

                            -- Squeeze past it: steer to a point SIDEWAYS of the stall rather
                            -- than at the blocked waypoint itself.
                            if stuckWp then
                                local aimAt = stuckWp.Position
                                local preferredSide = StuckMemory.chooseBypassSide(sp)
                                local bp = bypassPoint(sp, stuckWp.Position,
                                    preferredSide, target, getCharacter(),
                                    {root.Position.Y, target.Position.Y}, rayParams, stuckPoints)
                                if bp then aimAt = bp end
                                movementStatus = "Stuck - steering around obstacle"
                                local steered = steerToward(hum, root, aimAt, gen, target, 2.5)
                                if gen ~= movementGeneration then break end
                                if bp and targetIsValid(target) then
                                    if steered then
                                        if hasPhysicalHit then StuckMemory.recordBypassSuccess(sp, preferredSide) end
                                    else
                                        if hasPhysicalHit then StuckMemory.recordBypassFailure(sp, preferredSide) end
                                        StuckMemory.recordEvent("BypassFailed", root.Position, target,
                                            "recovery side=" .. tostring(preferredSide))
                                    end
                                else
                                    StuckMemory.recordEvent("BypassUnavailable", root.Position, target,
                                        "no grounded bypass point")
                                end
                            end

                            -- Same place keeps blocking us: plan with a wider margin.
                            if stuckStreak >= 2 then
                                wideMode = true
                                movementStatus = "Blocked; planning with a wider margin"
                            end
                        end
                    else
                        stuckStreak = 0
                        movementStatus = "Replanning from waypoint"
                    end
                end
                task.wait(0.05)
            end
        end, debug.traceback)
        if gen == movementGeneration then clearPathViz(); clearStuckBlockers() end
        if not ok then
            warn("[Sprout Movement] " .. tostring(err))
            if gen == movementGeneration then
                movementStatus = "Movement error"
                task.wait(2)
            end
        end
        if gen == movementGeneration then
            if movementStatus == "Reached target" and targetIsValid(target) then
                currentTarget = target
                pursuitTarget = target
            else
                currentTarget = nil
                if not targetIsValid(target) then pursuitTarget = nil end
                if movementStatus ~= "Waiting for hive" and movementStatus ~= "Waiting for character"
                    and movementStatus ~= "Target lost" and movementStatus ~= "Movement error" then
                    movementStatus = "Idle"
                end
            end
        end
    end)
end

--==================================================
-- TARGET SELECTION LOOP
--==================================================
task.spawn(function()
    while isCurrentRun() do
        if movementEnabled and updateHiveOwnership() then
            local collecting = Navigation.Farming.state == "COLLECTING"
                and os.clock() - (Navigation.Farming.lootStartedAt or os.clock()) < POST_SPROUT_LOOT_TIME
            local td = nil
            if not collecting then td = chooseTarget() end
            if td then
                if currentTarget ~= td.instance then
                    local waitingForRespawn = pursuitTarget == td.instance
                        and movementStatus == "Waiting for character"
                        and (not getRoot() or not getHumanoid())
                    if not waitingForRespawn then startMovingTo(td.instance) end
                elseif movementStatus == "Reached target" then
                    local root = getRoot()
                    if not isAtSprout(root, td.instance) then
                        currentTarget = nil
                        startMovingTo(td.instance)
                    end
                end
            else
                if currentTarget or pursuitTarget then stopMovement() end
                movementStatus = "No eligible Sprout"
            end
        else
            if currentTarget or pursuitTarget then stopMovement() end
            movementStatus = "Waiting for hive"
        end
        task.wait(MOVEMENT_UPDATE_RATE)
    end
end)

--==================================================
-- HTTP SERVER SEARCH
--==================================================
local function getServers()
    local url = "https://games.roblox.com/v1/games/" .. PlaceId .. "/servers/Public?sortOrder=Asc&limit=100"
    local rq =
        (typeof(request) == "function" and request) or
        (typeof(http_request) == "function" and http_request) or
        (typeof(syn) == "table" and typeof(syn.request) == "function" and syn.request) or
        (typeof(fluxus) == "table" and typeof(fluxus.request) == "function" and fluxus.request)
    local body
    if rq then
        local r = rq({Url = url, Method = "GET"})
        if not r then error("HTTP request returned no response") end
        local st = r.StatusCode or r.Status
        if st and tonumber(st) ~= 200 then error("HTTP status: " .. tostring(st)) end
        body = r.Body or r.body
    elseif typeof(game.HttpGet) == "function" then
        body = game:HttpGet(url)
    else error("No supported HTTP request method found") end
    if type(body) ~= "string" or body == "" then error("Empty server-list response") end
    local d = HttpService:JSONDecode(body)
    if type(d) ~= "table" or type(d.data) ~= "table" then error("Invalid server-list response") end
    return d.data
end

--==================================================
-- SERVER HOP
--==================================================
local function hopToRandomServer(force, resetAfterLoot)
    if hopping then return end
    if not force and not updateHiveOwnership() then
        notify("Waiting for a hive before automatic hopping."); return
    end
    if not force and not autoHoppingEnabled then return end
    if not force and scan() then
        noSproutSince = os.clock(); lootGraceActive = false; return
    end
    hopping = true
    Navigation.Farming.state = "SERVER_HOPPING"
    Navigation.Stats.serverHops += 1
    Navigation.Stats.scheduleSave()
    notify("Searching for a random server...")
    task.spawn(function()
        local ok, servers = pcall(getServers)
        if not ok then
            notify("Server search failed: " .. tostring(servers))
            hopping, noSproutSince = false, os.clock(); return
        end
        if not force and not autoHoppingEnabled then
            hopping = false; notify("Automatic hopping stopped."); return
        end
        local cands = {}
        for _, s in ipairs(servers) do
            if s.id and s.id ~= game.JobId and s.playing and s.maxPlayers
                and s.playing < s.maxPlayers then
                table.insert(cands, s)
            end
        end
        if #cands == 0 then
            notify("No available servers found.")
            hopping, noSproutSince = false, os.clock(); return
        end
        local tgt = cands[math.random(1, #cands)]
        if resetAfterLoot then
            if not force and not autoHoppingEnabled then hopping = false; return end
            if scan() then
                hopping, noSproutSince, lootGraceActive = false, os.clock(), false; return
            end
            resetCharacter()
        end
        if not force and not autoHoppingEnabled then
            hopping = false; notify("Automatic hopping stopped."); return
        end
        notify("Joining random server...")
        queueReload()
        local tok, terr = pcall(function()
            TeleportService:TeleportToPlaceInstance(PlaceId, tgt.id, Player)
        end)
        if not tok then
            notify("Teleport failed: " .. tostring(terr))
            hopping, noSproutSince = false, os.clock()
        end
    end)
end

local function buildUI()
--==================================================
-- GUI HELPERS
--==================================================
local oldGui = CoreGui:FindFirstChild("SproutFinderControls")
if oldGui then oldGui:Destroy() end

local screen = Instance.new("ScreenGui")
screen.Name = "SproutFinderControls"
screen.ResetOnSpawn = false
screen.Parent = CoreGui

local function addCorner(obj, r)
    local c = Instance.new("UICorner")
    c.CornerRadius = UDim.new(0, r or 6)
    c.Parent = obj
    return c
end

local function makeBtn(parent, name, text, size, pos, col, ts)
    local b = Instance.new("TextButton")
    b.Name = name; b.Size = size; b.Position = pos or UDim2.fromOffset(0, 0)
    b.BackgroundColor3 = col or Color3.fromRGB(35, 120, 65)
    b.TextColor3 = Color3.new(1, 1, 1)
    b.Text = text; b.TextSize = ts or 13
    b.Font = Enum.Font.GothamBold
    b.AutoButtonColor = true
    b.Parent = parent
    addCorner(b, 6)
    return b
end

--==================================================
-- COMPACT MAIN PANEL (top-right, collapsible)
--==================================================
local mainPanel = Instance.new("Frame")
mainPanel.Name = "MainPanel"
mainPanel.AnchorPoint = Vector2.new(1, 0)
mainPanel.Position = UDim2.new(1, -6, 0, 6)
mainPanel.Size = UDim2.fromOffset(170, 0)
mainPanel.AutomaticSize = Enum.AutomaticSize.Y
mainPanel.BackgroundColor3 = Color3.fromRGB(20, 24, 30)
mainPanel.BackgroundTransparency = 0.1
mainPanel.BorderSizePixel = 0
mainPanel.Parent = screen
addCorner(mainPanel, 10)

local mainLayout = Instance.new("UIListLayout")
mainLayout.Padding = UDim.new(0, 3)
mainLayout.SortOrder = Enum.SortOrder.LayoutOrder
mainLayout.Parent = mainPanel

local mainPad = Instance.new("UIPadding")
mainPad.PaddingTop = UDim.new(0, 4)
mainPad.PaddingBottom = UDim.new(0, 4)
mainPad.PaddingLeft = UDim.new(0, 4)
mainPad.PaddingRight = UDim.new(0, 4)
mainPad.Parent = mainPanel

local header = makeBtn(mainPanel, "Header", "SPROUT FINDER  ▾",
    UDim2.new(1, 0, 0, 22), UDim2.fromOffset(0, 0), Color3.fromRGB(40, 55, 75), 11)
header.LayoutOrder = 1

local collapsedChildren = {}

local function setPanelCollapsed(c)
    for _, ch in ipairs(collapsedChildren) do ch.Visible = not c end
    header.Text = c and "SPROUT FINDER  ▸" or "SPROUT FINDER  ▾"
end

header.Activated:Connect(function()
    setPanelCollapsed(mainLayout.AbsoluteContentSize.Y > 30 and true or false)
end)

local hopButton = makeBtn(mainPanel, "FindRandomServer", "HOP NOW",
    UDim2.new(1, 0, 0, 26), UDim2.fromOffset(0, 0), Color3.fromRGB(35, 120, 65), 13)
hopButton.LayoutOrder = 2
table.insert(collapsedChildren, hopButton)

local timerLabel = Instance.new("TextLabel")
timerLabel.Name = "AutoHopTimer"
timerLabel.Size = UDim2.new(1, 0, 0, 20)
timerLabel.BackgroundColor3 = Color3.fromRGB(20, 25, 20)
timerLabel.BackgroundTransparency = 0.1
timerLabel.TextColor3 = Color3.fromRGB(130, 255, 150)
timerLabel.TextSize = 10
timerLabel.Font = Enum.Font.GothamBold
timerLabel.Text = "CHECKING HIVE..."
timerLabel.LayoutOrder = 3
timerLabel.Parent = mainPanel
addCorner(timerLabel, 6)
table.insert(collapsedChildren, timerLabel)

local movementLabel = Instance.new("TextLabel")
movementLabel.Name = "MovementStatus"
movementLabel.Size = UDim2.new(1, 0, 0, 18)
movementLabel.BackgroundColor3 = Color3.fromRGB(20, 25, 20)
movementLabel.BackgroundTransparency = 0.1
movementLabel.TextColor3 = Color3.fromRGB(150, 210, 255)
movementLabel.TextSize = 9
movementLabel.Font = Enum.Font.GothamBold
movementLabel.Text = "MOVEMENT: IDLE"
movementLabel.LayoutOrder = 4
movementLabel.Parent = mainPanel
addCorner(movementLabel, 6)
table.insert(collapsedChildren, movementLabel)

-- Two-column button rows
local row1 = Instance.new("Frame")
row1.Name = "Row1"
row1.Size = UDim2.new(1, 0, 0, 26)
row1.BackgroundTransparency = 1
row1.LayoutOrder = 5
row1.Parent = mainPanel
table.insert(collapsedChildren, row1)

local row1Layout = Instance.new("UIListLayout")
row1Layout.FillDirection = Enum.FillDirection.Horizontal
row1Layout.Padding = UDim.new(0, 4)
row1Layout.SortOrder = Enum.SortOrder.LayoutOrder
row1Layout.Parent = row1

local stopButton = makeBtn(row1, "StopButton", "STOP",
    UDim2.fromOffset(81, 26), UDim2.fromOffset(0, 0), Color3.fromRGB(160, 55, 55), 12)
stopButton.LayoutOrder = 1

local menuButton = makeBtn(row1, "MenuButton", "MENU",
    UDim2.fromOffset(81, 26), UDim2.fromOffset(0, 0), Color3.fromRGB(45, 80, 145), 12)
menuButton.LayoutOrder = 2

local row2 = Instance.new("Frame")
row2.Name = "Row2"
row2.Size = UDim2.new(1, 0, 0, 24)
row2.BackgroundTransparency = 1
row2.LayoutOrder = 6
row2.Parent = mainPanel
table.insert(collapsedChildren, row2)

local row2Layout = Instance.new("UIListLayout")
row2Layout.FillDirection = Enum.FillDirection.Horizontal
row2Layout.Padding = UDim.new(0, 4)
row2Layout.SortOrder = Enum.SortOrder.LayoutOrder
row2Layout.Parent = row2

local pathVizButton = makeBtn(row2, "PathVizToggle",
    "VIZ: " .. (SHOW_PATH_VISUAL and "ON" or "OFF"),
    UDim2.fromOffset(81, 24), UDim2.fromOffset(0, 0), Color3.fromRGB(45, 110, 90), 10)
pathVizButton.LayoutOrder = 1
pathVizButton.Activated:Connect(function()
    SHOW_PATH_VISUAL = not SHOW_PATH_VISUAL
    pathVizButton.Text = "VIZ: " .. (SHOW_PATH_VISUAL and "ON" or "OFF")
    if not SHOW_PATH_VISUAL then clearPathViz() end
end)

local logToggleButton = makeBtn(row2, "LogToggle",
    "LOG: OFF", UDim2.fromOffset(81, 24), UDim2.fromOffset(0, 0),
    Color3.fromRGB(60, 60, 80), 10)
logToggleButton.LayoutOrder = 2

local buildLabel = Instance.new("TextLabel")
buildLabel.Name = "BuildVersion"
buildLabel.Size = UDim2.new(1, 0, 0, 14)
buildLabel.BackgroundTransparency = 1
buildLabel.TextColor3 = Color3.fromRGB(255, 220, 120)
buildLabel.TextSize = 9
buildLabel.Font = Enum.Font.GothamBold
buildLabel.Text = "BUILD: " .. SCRIPT_VERSION
buildLabel.LayoutOrder = 7
buildLabel.Parent = mainPanel
table.insert(collapsedChildren, buildLabel)

local scriptDiagLabel = Instance.new("TextLabel")
scriptDiagLabel.Name = "ScriptDiag"
scriptDiagLabel.Size = UDim2.new(1, 0, 0, 40)
scriptDiagLabel.BackgroundColor3 = Color3.fromRGB(20, 20, 28)
scriptDiagLabel.BackgroundTransparency = 0.1
scriptDiagLabel.TextColor3 = Color3.fromRGB(200, 200, 230)
scriptDiagLabel.TextSize = 8
scriptDiagLabel.Font = Enum.Font.Code
scriptDiagLabel.Text = "DIAG: starting..."
scriptDiagLabel.TextXAlignment = Enum.TextXAlignment.Left
scriptDiagLabel.TextWrapped = true
scriptDiagLabel.LayoutOrder = 8
scriptDiagLabel.Parent = mainPanel
addCorner(scriptDiagLabel, 6)
table.insert(collapsedChildren, scriptDiagLabel)

--==================================================
-- LOG PANEL (bottom-left, overlay)
--==================================================
local logPanel = Instance.new("ScrollingFrame")
logPanel.Name = "LogPanel"
logPanel.Size = UDim2.new(0.62, -12, 0.34, -12)
logPanel.Position = UDim2.new(0, 6, 1, -6)
logPanel.AnchorPoint = Vector2.new(0, 1)
logPanel.BackgroundColor3 = Color3.fromRGB(10, 12, 16)
logPanel.BackgroundTransparency = 0.15
logPanel.BorderSizePixel = 0
logPanel.ScrollBarThickness = 6
logPanel.CanvasSize = UDim2.new(0, 0, 0, 0)
logPanel.Visible = false
logPanel.Parent = screen
addCorner(logPanel, 8)

local logLayout = Instance.new("UIListLayout")
logLayout.SortOrder = Enum.SortOrder.LayoutOrder
logLayout.Padding = UDim.new(0, 1)
logLayout.Parent = logPanel

local logHeader = Instance.new("Frame")
logHeader.Name = "Header"
logHeader.Size = UDim2.new(1, -8, 0, 24)
logHeader.Position = UDim2.fromOffset(4, 4)
logHeader.BackgroundTransparency = 1
logHeader.Parent = logPanel

local diagButton = makeBtn(logHeader, "DiagButton", "DIAGNOSE",
    UDim2.fromOffset(110, 22), UDim2.fromOffset(0, 0), Color3.fromRGB(45, 90, 145), 10)
diagButton.Activated:Connect(runDiagnosis)

local logLabels = {}
local clearLogButton = makeBtn(logHeader, "ClearLog", "CLEAR",
    UDim2.fromOffset(60, 22), UDim2.fromOffset(116, 0), Color3.fromRGB(90, 55, 55), 10)
clearLogButton.Activated:Connect(function()
    table.clear(sfLogLines)
    for _, ch in ipairs(logPanel:GetChildren()) do
        if ch:IsA("TextLabel") then ch:Destroy() end
    end
    logPanel.CanvasSize = UDim2.new(0, 0, 0, 0)
    table.clear(logLabels)
end)

logToggleButton.Activated:Connect(function()
    logPanel.Visible = not logPanel.Visible
    logToggleButton.Text = logPanel.Visible and "LOG: ON" or "LOG: OFF"
end)

local logLineCount = 0
local function appendLogLine(line)
    local lbl = Instance.new("TextLabel")
    lbl.Name = "LogLine_" .. logLineCount
    logLineCount += 1
    lbl.Size = UDim2.new(1, -8, 0, 13)
    lbl.BackgroundTransparency = 1
    if line:find("%[WARN%]") then lbl.TextColor3 = Color3.fromRGB(255, 150, 150)
    elseif line:find("=== DIAGNOSE") or line:find("=== END") then
        lbl.TextColor3 = Color3.fromRGB(255, 220, 120)
    else lbl.TextColor3 = Color3.fromRGB(180, 220, 255) end
    lbl.TextSize = 9
    lbl.Font = Enum.Font.Code
    lbl.TextXAlignment = Enum.TextXAlignment.Left
    lbl.TextTruncate = Enum.TextTruncate.AtEnd
    lbl.Text = line
    lbl.LayoutOrder = logLineCount
    lbl.Parent = logPanel
    table.insert(logLabels, lbl)
    while #logLabels > 200 do
        local old = table.remove(logLabels, 1)
        if old then old:Destroy() end
    end
    logPanel.CanvasSize = UDim2.new(0, 0, 0, logLayout.AbsoluteContentSize.Y + 30)
    logPanel.CanvasPosition = Vector2.new(0, math.max(0,
        logLayout.AbsoluteContentSize.Y - logPanel.AbsoluteSize.Y + 40))
end
table.insert(sfLogListeners, appendLogLine)
for _, line in ipairs(sfLogLines) do appendLogLine(line) end

--==================================================
-- SETTINGS MENU (compact, fits any screen)
--==================================================
local menu = Instance.new("Frame")
menu.Name = "SproutSettingsMenu"
menu.Size = UDim2.new(0.94, 0, 0.82, 0)
menu.Position = UDim2.fromScale(0.5, 0.5)
menu.AnchorPoint = Vector2.new(0.5, 0.5)
menu.BackgroundColor3 = Color3.fromRGB(24, 28, 35)
menu.Visible = false
menu.Parent = screen
addCorner(menu, 10)

local menuLayout = Instance.new("UIListLayout")
menuLayout.Padding = UDim.new(0, 4)
menuLayout.SortOrder = Enum.SortOrder.LayoutOrder
menuLayout.Parent = menu

local menuPad = Instance.new("UIPadding")
menuPad.PaddingTop = UDim.new(0, 6)
menuPad.PaddingBottom = UDim.new(0, 6)
menuPad.PaddingLeft = UDim.new(0, 6)
menuPad.PaddingRight = UDim.new(0, 6)
menuPad.Parent = menu

-- Title row with close X
local titleRow = Instance.new("Frame")
titleRow.Name = "TitleRow"
titleRow.Size = UDim2.new(1, 0, 0, 26)
titleRow.BackgroundTransparency = 1
titleRow.LayoutOrder = 1
titleRow.Parent = menu

local menuTitle = Instance.new("TextLabel")
menuTitle.Size = UDim2.new(1, -32, 1, 0)
menuTitle.Position = UDim2.fromOffset(2, 0)
menuTitle.BackgroundTransparency = 1
menuTitle.Text = "SETTINGS  |  " .. SCRIPT_VERSION
menuTitle.TextColor3 = Color3.new(1, 1, 1)
menuTitle.Font = Enum.Font.GothamBold
menuTitle.TextSize = 13
menuTitle.TextXAlignment = Enum.TextXAlignment.Left
menuTitle.Parent = titleRow

local closeButton = makeBtn(titleRow, "CloseMenu", "X",
    UDim2.fromOffset(26, 26), UDim2.new(1, -26, 0, 0),
    Color3.fromRGB(130, 55, 55), 14)
closeButton.Activated:Connect(function() menu.Visible = false end)

-- Tabs row (3 equal buttons)
local tabsRow = Instance.new("Frame")
tabsRow.Name = "TabsRow"
tabsRow.Size = UDim2.new(1, 0, 0, 26)
tabsRow.BackgroundTransparency = 1
tabsRow.LayoutOrder = 2
tabsRow.Parent = menu

local tabsLayout = Instance.new("UIListLayout")
tabsLayout.FillDirection = Enum.FillDirection.Horizontal
tabsLayout.Padding = UDim.new(0, 3)
tabsLayout.SortOrder = Enum.SortOrder.LayoutOrder
tabsLayout.Parent = tabsRow

local function tabBtn(name, text, col)
    local b = makeBtn(tabsRow, name, text, UDim2.new(1/3, -2, 1, 0),
        UDim2.fromOffset(0, 0), col, 11)
    return b
end

local fieldTab = tabBtn("FieldsTab", "FIELDS", Color3.fromRGB(45, 110, 70))
local typeTab = tabBtn("TypesTab", "TYPES", Color3.fromRGB(75, 65, 105))
local priorityTab = tabBtn("PriorityTab", "PRIORITY", Color3.fromRGB(100, 75, 45))

-- ALL button (full width)
local allButton = makeBtn(menu, "SelectAll", "ALL",
    UDim2.new(1, 0, 0, 24), UDim2.fromOffset(0, 0), Color3.fromRGB(35, 120, 65), 11)
allButton.LayoutOrder = 3

-- Selection list
local selectionList = Instance.new("ScrollingFrame")
selectionList.Name = "SelectionList"
selectionList.Size = UDim2.new(1, 0, 1, -110)
selectionList.BackgroundColor3 = Color3.fromRGB(17, 20, 26)
selectionList.BorderSizePixel = 0
selectionList.ScrollBarThickness = 5
selectionList.CanvasSize = UDim2.new(0, 0, 0, 0)
selectionList.LayoutOrder = 4
selectionList.Parent = menu
addCorner(selectionList, 6)

local listLayout = Instance.new("UIGridLayout")
listLayout.CellSize = UDim2.new(0.5, -4, 0, 30)
listLayout.CellPadding = UDim2.fromOffset(4, 4)
listLayout.SortOrder = Enum.SortOrder.LayoutOrder
listLayout.Parent = selectionList
listLayout:GetPropertyChangedSignal("AbsoluteContentSize"):Connect(function()
    selectionList.CanvasSize = UDim2.new(0, 0, 0, listLayout.AbsoluteContentSize.Y + 8)
end)

local activeTab = "FIELDS"
local fieldRows, typeRows = {}, {}

local function clearRows()
    for _, ch in ipairs(selectionList:GetChildren()) do
        if ch ~= listLayout then ch:Destroy() end
    end
    table.clear(fieldRows); table.clear(typeRows)
end

local function updateMenuButtons()
    fieldTab.BackgroundColor3 = activeTab == "FIELDS" and Color3.fromRGB(45,110,70) or Color3.fromRGB(55,55,70)
    typeTab.BackgroundColor3 = activeTab == "TYPES" and Color3.fromRGB(100,70,130) or Color3.fromRGB(55,55,70)
    priorityTab.BackgroundColor3 = activeTab == "PRIORITY" and Color3.fromRGB(140,95,45) or Color3.fromRGB(65,55,45)
    allButton.Visible = activeTab ~= "PRIORITY"
    allButton.Text = activeTab == "FIELDS" and "ALL FIELDS" or "ALL TYPES"
    listLayout.CellSize = activeTab == "PRIORITY"
        and UDim2.new(1, -4, 0, 34)
        or UDim2.new(0.5, -4, 0, 30)
end

local function updateFieldRows()
    for n, r in pairs(fieldRows) do
        local c = allFieldsSelected or selectedFields[n]
        r.Text = (c and "✓ " or "") .. n
        r.BackgroundColor3 = c and Color3.fromRGB(40,105,65) or Color3.fromRGB(45,50,60)
    end
end

local function updateTypeRows()
    for n, r in pairs(typeRows) do
        local c = allTypesSelected or selectedTypes[n]
        r.Text = (c and "✓ " or "") .. n
        r.BackgroundColor3 = c and Color3.fromRGB(100,65,130) or Color3.fromRGB(45,50,60)
    end
end

local function rebuildFieldList()
    clearRows()
    for i, n in ipairs(availableFields) do
        local r = makeBtn(selectionList, "Field_" .. i, "", UDim2.new(0, 0, 0, 30),
            UDim2.fromOffset(0, 0), Color3.fromRGB(45,50,60), 10)
        r.LayoutOrder = i
        r.TextXAlignment = Enum.TextXAlignment.Left
        r.TextSize = 10
        r.Font = Enum.Font.Gotham
        r.Activated:Connect(function()
            if allFieldsSelected then
                allFieldsSelected = false
                for _, f in ipairs(availableFields) do selectedFields[f] = true end
            end
            selectedFields[n] = not selectedFields[n]
            updateFieldRows(); saveSettings()
            noSproutSince, previouslyFound, lootGraceActive = os.clock(), false, false
        end)
        fieldRows[n] = r
    end
    updateFieldRows()
end

local function rebuildTypeList()
    clearRows()
    for i, n in ipairs(sproutTypes) do
        local r = makeBtn(selectionList, "Type_" .. i, "", UDim2.new(0, 0, 0, 30),
            UDim2.fromOffset(0, 0), Color3.fromRGB(45,50,60), 10)
        r.LayoutOrder = i
        r.TextXAlignment = Enum.TextXAlignment.Left
        r.TextSize = 10
        r.Font = Enum.Font.Gotham
        r.Activated:Connect(function()
            if allTypesSelected then
                allTypesSelected = false
                for _, t in ipairs(sproutTypes) do selectedTypes[t] = true end
            end
            selectedTypes[n] = not selectedTypes[n]
            updateTypeRows(); saveSettings()
            noSproutSince, previouslyFound, lootGraceActive = os.clock(), false, false
        end)
        typeRows[n] = r
    end
    updateTypeRows()
end

local function rebuildPriorityList()
    clearRows()
    for i, n in ipairs(priorityOrder) do
        local row = Instance.new("Frame")
        row.Name = "Priority_" .. i
        row.LayoutOrder = i
        row.BackgroundColor3 = Color3.fromRGB(65,55,43)
        row.Parent = selectionList
        addCorner(row, 5)

        local lbl = Instance.new("TextLabel")
        lbl.BackgroundTransparency = 1
        lbl.Position = UDim2.fromOffset(6, 0)
        lbl.Size = UDim2.new(1, -80, 1, 0)
        lbl.Font = Enum.Font.GothamBold
        lbl.TextSize = 10
        lbl.TextColor3 = Color3.new(1,1,1)
        lbl.TextXAlignment = Enum.TextXAlignment.Left
        lbl.Text = string.format("%d. %s", i, n)
        lbl.Parent = row

        local up = makeBtn(row, "Up", "▲", UDim2.fromOffset(32, 26),
            UDim2.new(1, -68, 0.5, -13), Color3.fromRGB(45,110,70), 12)
        local dn = makeBtn(row, "Dn", "▼", UDim2.fromOffset(32, 26),
            UDim2.new(1, -34, 0.5, -13), Color3.fromRGB(130,85,40), 12)

        local function move(delta)
            local ci
            for k, t in ipairs(priorityOrder) do if t == n then ci = k; break end end
            if not ci then return end
            local ni = ci + delta
            if ni < 1 or ni > #priorityOrder then return end
            priorityOrder[ci], priorityOrder[ni] = priorityOrder[ni], priorityOrder[ci]
            saveSettings(); rebuildPriorityList()
        end
        up.Activated:Connect(function() move(-1) end)
        dn.Activated:Connect(function() move(1) end)
    end
end

local function showTab(tab)
    activeTab = tab
    clearRows()
    updateMenuButtons()
    if tab == "FIELDS" then rebuildFieldList()
    elseif tab == "TYPES" then rebuildTypeList()
    else rebuildPriorityList() end
end

fieldTab.Activated:Connect(function() showTab("FIELDS") end)
typeTab.Activated:Connect(function() showTab("TYPES") end)
priorityTab.Activated:Connect(function() showTab("PRIORITY") end)

allButton.Activated:Connect(function()
    if activeTab == "FIELDS" then
        allFieldsSelected = true
        table.clear(selectedFields); updateFieldRows()
    elseif activeTab == "TYPES" then
        allTypesSelected = true
        table.clear(selectedTypes); updateTypeRows()
    end
    saveSettings()
    noSproutSince, previouslyFound, lootGraceActive = os.clock(), false, false
end)

menuButton.Activated:Connect(function()
    menu.Visible = not menu.Visible
    if menu.Visible then showTab(activeTab) end
end)


local function updateStopButton()
    if autoHoppingEnabled then
        stopButton.Text = "STOP"
        stopButton.BackgroundColor3 = Color3.fromRGB(160,55,55)
    else
        stopButton.Text = "RESUME"
        stopButton.BackgroundColor3 = Color3.fromRGB(35,125,65)
    end
end

return {
    screen = screen,
    stopButton = stopButton,
    hopButton = hopButton,
    timerLabel = timerLabel,
    movementLabel = movementLabel,
    scriptDiagLabel = scriptDiagLabel,
    showTab = showTab,
    updateStopButton = updateStopButton,
}
end

local ui = buildUI()

--==================================================
-- STOP / HOP / TELEPORT
--==================================================
ui.stopButton.Activated:Connect(function()
    autoHoppingEnabled = not autoHoppingEnabled
    noSproutSince, lootGraceActive = os.clock(), false
    local ok, f = pcall(scan)
    previouslyFound = ok and f or false
    ui.updateStopButton()
    notify(autoHoppingEnabled and "Automatic server hopping resumed."
        or "Automatic hopping stopped. ESP remains active.")
end)

ui.hopButton.Activated:Connect(function() hopToRandomServer(true, false) end)

TeleportService.TeleportInitFailed:Connect(function(player, result, err)
    if player == Player then
        hopping, noSproutSince = false, os.clock()
        notify("Teleport failed: " .. tostring(err))
    end
end)

--==================================================
-- INITIALIZE (with camera reset)
--==================================================
resetCamera()
ui.showTab("FIELDS")
ui.updateStopButton()
print("[Sprout Finder] build " .. SCRIPT_VERSION .. " loaded; streaming=" .. tostring(workspace.StreamingEnabled) .. "; " .. getCameraDiagnostic())
notify("Sprout Finder " .. SCRIPT_VERSION .. " loaded. Checking hive ownership...")

--==================================================
-- FARMING LIFECYCLE RECONCILIATION
--==================================================
local function updateFarmingLifecycle()
    local farm = Navigation.Farming
    Navigation.Farming.reconcileTarget()
    if farm.state == "COLLECTING" and os.clock() - (farm.lootStartedAt or os.clock()) >= POST_SPROUT_LOOT_TIME then
        farm.state = "VERIFYING"
        farm.lastStatus = "Loot window elapsed; collection is not independently observable"
        -- A cycle is counted as processed, not as a verified loot pickup.
        Navigation.Stats.completedCycles += 1
        Navigation.Stats.scheduleSave()
        Navigation.Stats.increment("byField",farm.targetField or "Unknown_Field","completedCycles")
        Navigation.Stats.increment("bySprout",farm.targetStatKey or "Unknown_Sprout","completedCycles")
        farm.target = nil
    elseif farm.state == "VERIFYING" then
        farm.state = "SEARCHING"
    end
end

--==================================================
-- HOP LOOP
--==================================================
task.spawn(function()
    while isCurrentRun() do
        if Navigation.Stats.dirty then Navigation.Stats.flush() end
        task.wait(15)
    end
end)

task.spawn(function()
    noSproutSince = os.clock()
    while isCurrentRun() do
        local ok, found = pcall(scan)
        updateFarmingLifecycle()
        if ok then
            if not updateHiveOwnership() then
                ui.timerLabel.Text = hiveStatus
                previouslyFound = found; noSproutSince = os.clock(); lootGraceActive = false
            elseif not autoHoppingEnabled then
                previouslyFound = found; noSproutSince = os.clock(); lootGraceActive = false
                ui.timerLabel.Text = "AUTO HOP: STOPPED"
            else
                if found then
                    noSproutSince = os.clock(); lootGraceActive = false
                    if Navigation.Farming.state ~= "NAVIGATING" and Navigation.Farming.state ~= "BREAKING"
                        and Navigation.Farming.state ~= "COLLECTING" then
                        Navigation.Farming.state = "SEARCHING"
                    end
                elseif previouslyFound then
                    noSproutSince = os.clock(); lootGraceActive = true
                    if Navigation.Farming.state ~= "COLLECTING" then
                        Navigation.Farming.state = "COLLECTING"
                        Navigation.Farming.collectionVerified = false
                        Navigation.Farming.lootStartedAt = os.clock()
                        Navigation.Farming.lastStatus = "No eligible sprouts remain; loot grace window started"
                    end
                    notify("Matching Sprout disappeared! 30 seconds to loot.")
                end
                previouslyFound = found
                if found then ui.timerLabel.Text = "SPROUT FOUND - STAYING"
                elseif hopping then ui.timerLabel.Text = "JOINING SERVER..."
                else
                    local wt = lootGraceActive and POST_SPROUT_LOOT_TIME or AUTO_HOP_DELAY
                    local el = os.clock() - noSproutSince
                    local rem = math.max(0, math.ceil(wt - el))
                    ui.timerLabel.Text = (lootGraceActive and "LOOT TIME: " or "NEXT HOP: ") .. rem .. "s"
                    if rem <= 0 then
                        local sr = lootGraceActive
                        if sr then
                            Navigation.Farming.state = "VERIFYING"
                            Navigation.Farming.lastStatus = "Loot window elapsed; collection cannot be independently verified by this script"
                            Navigation.Farming.collectionVerified = false
                        end
                        lootGraceActive = false
                        hopToRandomServer(false, sr)
                    end
                end
            end
        else
            ui.timerLabel.Text = "SCANNER ERROR"
            warn("[Sprout Finder] Scan error:", found)
        end
        ui.movementLabel.Text = "MOVE: " .. movementStatus
        local mp = Navigation.Movement.refresh()
        ui.scriptDiagLabel.Text = string.format(
            "run %d/%d active=%s target=%s gen=%d\nFarm=%s | speed=%.1f jump=%.1f | nav=%d/%d",
            RUN_ID, runEnv.__SproutFinderRun, tostring(isCurrentRun()),
            currentTarget and getSproutType(currentTarget) or "none", movementGeneration,
            tostring(Navigation.Farming.state), mp.speed, mp.jumpPower,
            Navigation.Stats.navigationSuccesses, Navigation.Stats.navigationAttempts)
        task.wait(REFRESH_RATE)
    end
    movementGeneration += 1
    for s in pairs(Tracked) do removeESP(s) end
    pcall(function() idledConnection:Disconnect() end)
    pcall(function() if pathVizFolder then pathVizFolder:Destroy() end end)
    pcall(function() if navLinkFolder then navLinkFolder:Destroy() end end)
    pcall(function() ui.screen:Destroy() end)
end)

notify("Sprout Finder initialized!")
