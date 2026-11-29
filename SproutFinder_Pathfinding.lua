--[[
    BEE SWARM SIMULATOR
    SPROUT FINDER + HIVE CLAIMING + AUTO SERVER HOPPER
    + SPROUT PRIORITY + IMPROVED AUTO MOVEMENT
    Delta Android

    INCLUDED:
    - Sprout ESP and scanning
    - Field/type filters
    - Persistent field/type/priority settings
    - Hive claiming and ownership verification
    - Automatic and manual server hopping
    - 30-second post-Sprout loot grace period
    - STOP / RESUME automatic hopping
    - Configurable Sprout priority with UP/DOWN controls
    - Pathfinding-first obstacle avoidance to reachable approach points
    - Ground probing for approach points
    - Jump waypoints, blocked-path detection, stuck recovery and replanning
    - Raycast obstacle-steering fallback when navmesh routes fail

    NOT INCLUDED:
    - Sprout attacking/breaking
    - Loot/token collection
    - Custom ladder climbing
]]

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

-- Prevent duplicate loops/GUI instances when the script is re-executed.
local runEnv = _G
if type(getgenv) == "function" then
    local ok, env = pcall(getgenv)
    if ok and type(env) == "table" then runEnv = env end
end
runEnv.__SproutFinderRun = (runEnv.__SproutFinderRun or 0) + 1
local RUN_ID = runEnv.__SproutFinderRun
local function isCurrentRun()
    return runEnv.__SproutFinderRun == RUN_ID
end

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
local STUCK_TIMEOUT = 3.5
local TARGET_REACHED_DISTANCE = 9
local WAYPOINT_REACHED_DISTANCE = 4
local TARGET_REPATH_DISTANCE = 6

local AGENT_RADIUS = 2
local AGENT_HEIGHT = 5
local AGENT_CAN_JUMP = true
local AGENT_JUMP_HEIGHT = 8
local AGENT_MAX_SLOPE = 45

local ESP_COLOR = Color3.fromRGB(80, 255, 120)
local SETTINGS_FILE = "SproutFinder_FieldSettings.json"

--==================================================
-- VARIABLES
--==================================================
local Tracked = {}
local hopping = false
local autoHoppingEnabled = true
local noSproutSince = os.clock()
local previouslyFound = false
local lootGraceActive = false

local selectedFields = {}
local allFieldsSelected = true
local availableFields = {}
local fieldZones = {}
local selectedTypes = {}
local allTypesSelected = true

local hiveClaimed = false
local hiveClaiming = false
local currentHive = nil
local hiveStatus = "Checking hive ownership..."

local currentTarget = nil
local movementEnabled = true
local movementStatus = "Waiting for hive"
local movementGeneration = 0

local sproutTypes = {
    "Sprout", "Rare Sprout", "Epic Sprout", "Legendary Sprout",
    "Supreme Sprout", "Moon Sprout", "Gummy Sprout"
}

-- First item is highest priority.
local priorityOrder = {
    "Gummy Sprout", "Moon Sprout", "Supreme Sprout",
    "Legendary Sprout", "Epic Sprout", "Rare Sprout", "Sprout"
}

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
    if type(getgenv) == "function" then
        pcall(function() env = getgenv() end)
    end
    if env and type(env[name]) == "function" then return env[name] end
    if type(_G[name]) == "function" then return _G[name] end
    return nil
end

local isfileFunction = getExecutorFunction("isfile")
local readfileFunction = getExecutorFunction("readfile")
local writefileFunction = getExecutorFunction("writefile")

--==================================================
-- FIELD EXCLUSIONS
--==================================================
local excludedFields = {
    bluebrickfield = true, hubfield = true, mixedbrickfield = true,
    redbrickfield = true, whitebrickfield = true, antfield = true
}

local function normalizeFieldName(name)
    return string.lower(name):gsub("[%s_%-]", "")
end

local function isExcludedField(name)
    return excludedFields[normalizeFieldName(name)] == true
end

--==================================================
-- PERSISTENT SETTINGS
--==================================================
local function saveSettings()
    if not writefileFunction then return false end
    local savedFields, savedTypes = {}, {}
    for name, selected in pairs(selectedFields) do
        if selected and not isExcludedField(name) then
            table.insert(savedFields, name)
        end
    end
    for name, selected in pairs(selectedTypes) do
        if selected then table.insert(savedTypes, name) end
    end
    local settings = {
        version = 4,
        allFieldsSelected = allFieldsSelected,
        selectedFields = savedFields,
        allTypesSelected = allTypesSelected,
        selectedTypes = savedTypes,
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
    local exists = false
    pcall(function() exists = isfileFunction(SETTINGS_FILE) == true end)
    if not exists then return end

    local ok, settings = pcall(function()
        return HttpService:JSONDecode(readfileFunction(SETTINGS_FILE))
    end)
    if not ok or type(settings) ~= "table" then
        notify("Saved settings could not be loaded.")
        return
    end

    allFieldsSelected = settings.allFieldsSelected ~= false
    allTypesSelected = settings.allTypesSelected ~= false
    table.clear(selectedFields)
    table.clear(selectedTypes)

    if type(settings.selectedFields) == "table" then
        for _, name in ipairs(settings.selectedFields) do
            if type(name) == "string" and not isExcludedField(name) then
                selectedFields[name] = true
            end
        end
    end
    if type(settings.selectedTypes) == "table" then
        for _, name in ipairs(settings.selectedTypes) do
            for _, valid in ipairs(sproutTypes) do
                if name == valid then selectedTypes[name] = true end
            end
        end
    end

    if type(settings.priorityOrder) == "table" then
        local restored, seen = {}, {}
        for _, name in ipairs(settings.priorityOrder) do
            for _, valid in ipairs(sproutTypes) do
                if name == valid and not seen[name] then
                    table.insert(restored, name)
                    seen[name] = true
                end
            end
        end
        for _, name in ipairs(sproutTypes) do
            if not seen[name] then table.insert(restored, name) end
        end
        priorityOrder = restored
    end
    notify("Previous settings restored.")
end

loadSettings()

--==================================================
-- HIVE CLAIMING
--==================================================
local function getHiveOwner(hive)
    local owner = hive and hive:FindFirstChild("Owner")
    if owner and owner:IsA("ObjectValue") then return owner.Value end
    return nil
end

local function getHiveID(hive)
    local id = hive and hive:FindFirstChild("HiveID")
    if id and (id:IsA("IntValue") or id:IsA("NumberValue")) then
        return id.Value
    end
    return nil
end

local function findOwnedHive()
    for _, hive in ipairs(Honeycombs:GetChildren()) do
        if getHiveOwner(hive) == Player then return hive end
    end
    return nil
end

local function findAvailableHive()
    for _, hive in ipairs(Honeycombs:GetChildren()) do
        local owner = hive:FindFirstChild("Owner")
        local id = getHiveID(hive)
        if owner and owner:IsA("ObjectValue") and owner.Value == nil
            and type(id) == "number" then
            return hive, id
        end
    end
    return nil, nil
end

local function updateHiveOwnership()
    local owned = findOwnedHive()
    if owned then
        currentHive = owned
        hiveClaimed = true
        hiveStatus = "Hive claimed: " .. owned.Name
        return true
    end
    currentHive = nil
    hiveClaimed = false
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
            currentHive = hive
            hiveClaimed = true
            hiveStatus = "Hive claimed: " .. hive.Name
            notify("Successfully claimed " .. hive.Name .. "!")
            return true
        end
        local owned = findOwnedHive()
        if owned then
            currentHive = owned
            hiveClaimed = true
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
            local hive, id = findAvailableHive()
            if hive and id then
                hiveStatus = "Available hive found: " .. hive.Name
                claimHive(hive, id)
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

    local minX, minY, minZ = math.huge, math.huge, math.huge
    local maxX, maxY, maxZ = -math.huge, -math.huge, -math.huge
    local found = false
    for _, part in ipairs(zone:GetDescendants()) do
        if part:IsA("BasePart") then
            found = true
            local half, pos = part.Size / 2, part.Position
            minX = math.min(minX, pos.X - half.X)
            minY = math.min(minY, pos.Y - half.Y)
            minZ = math.min(minZ, pos.Z - half.Z)
            maxX = math.max(maxX, pos.X + half.X)
            maxY = math.max(maxY, pos.Y + half.Y)
            maxZ = math.max(maxZ, pos.Z + half.Z)
        end
    end
    if not found then return nil, nil end
    local center = Vector3.new((minX + maxX)/2, (minY + maxY)/2, (minZ + maxZ)/2)
    local size = Vector3.new(maxX-minX, maxY-minY, maxZ-minZ)
    return CFrame.new(center), size
end

local function loadFieldZones()
    table.clear(availableFields)
    table.clear(fieldZones)
    local folder = workspace:FindFirstChild("FlowerZones") or workspace:WaitForChild("FlowerZones", 15)
    if not folder then notify("FlowerZones folder not found!") return end
    for _, zone in ipairs(folder:GetChildren()) do
        if not isExcludedField(zone.Name) then
            local cf, size = getZoneBounds(zone)
            if cf and size then
                table.insert(availableFields, zone.Name)
                table.insert(fieldZones, {name = zone.Name, cf = cf, size = size})
            end
        end
    end
    table.sort(availableFields)
    notify("Loaded " .. #availableFields .. " fields.")
end

local function getSproutField(position)
    local best, smallest = nil, math.huge
    for _, zone in ipairs(fieldZones) do
        local p = zone.cf:PointToObjectSpace(position)
        local s = zone.size
        if math.abs(p.X) <= s.X/2 + 1 and math.abs(p.Y) <= s.Y/2 + 5
            and math.abs(p.Z) <= s.Z/2 + 1 then
            local volume = s.X * s.Y * s.Z
            if volume < smallest then smallest, best = volume, zone.name end
        end
    end
    return best or "Unknown"
end

local function isFieldSelected(name)
    return allFieldsSelected or selectedFields[name] == true
end

--==================================================
-- SPROUT DETECTION / CLASSIFICATION
--==================================================
local function isSprout(obj)
    return obj:IsA("BasePart") and obj:FindFirstChild("GrowthStep") ~= nil
end

local function getBillboardText(sprout)
    local guiPos = sprout:FindFirstChild("GuiPos")
    local gui = guiPos and guiPos:FindFirstChild("Gui")
    local frame = gui and gui:FindFirstChild("Frame")
    local label = frame and frame:FindFirstChild("TextLabel")
    return label and label.Text or "Unknown"
end

local function getGrowth(sprout)
    local growth = sprout:FindFirstChild("GrowthStep")
    return growth and tostring(growth.Value) or "Unknown"
end

local function getSproutType(sprout)
    local hue, saturation, value = sprout.Color:ToHSV()
    local material = sprout.Material
    local transparency = sprout.Transparency
    local light = sprout:FindFirstChild("PointLight")
    local glowing = material == Enum.Material.Neon or
        (light and light:IsA("PointLight") and light.Enabled)

    if (hue >= 0.88 or hue <= 0.04) and
        (transparency > 0.05 or material == Enum.Material.Glass) then
        return "Gummy Sprout"
    end
    if saturation <= 0.13 and value >= 0.45 and value <= 0.9 then
        return "Rare Sprout"
    end
    if hue >= 0.075 and hue <= 0.17 and saturation >= 0.3 then
        return "Epic Sprout"
    end
    if hue >= 0.38 and hue <= 0.52 and saturation >= 0.2 then
        return "Legendary Sprout"
    end
    if hue >= 0.52 and hue <= 0.69 and saturation >= 0.2 and glowing then
        return "Moon Sprout"
    end
    if hue >= 0.18 and hue <= 0.39 and saturation >= 0.2 then
        return glowing and "Supreme Sprout" or "Sprout"
    end
    return "Unknown"
end

local function isTypeSelected(name)
    return allTypesSelected or selectedTypes[name] == true
end

--==================================================
-- CHARACTER HELPERS
--==================================================
local function getCharacter() return Player.Character end
local function getHumanoid()
    local character = getCharacter()
    return character and character:FindFirstChildOfClass("Humanoid")
end
local function getRoot()
    local character = getCharacter()
    return character and character:FindFirstChild("HumanoidRootPart")
end

local function resetCharacter()
    local humanoid = getHumanoid()
    if humanoid and humanoid.Health > 0 then
        notify("Looting finished! Resetting character...")
        pcall(function() humanoid.Health = 0 end)
        task.wait(1)
    end
end

--==================================================
-- TARGET SELECTION
--==================================================
local function getEligibleSprouts()
    local results = {}
    for _, obj in ipairs(SproutFolder:GetChildren()) do
        if isSprout(obj) then
            local fieldName = getSproutField(obj.Position)
            local typeName = getSproutType(obj)
            if isFieldSelected(fieldName) and isTypeSelected(typeName) then
                table.insert(results, {
                    instance = obj, field = fieldName,
                    type = typeName, position = obj.Position
                })
            end
        end
    end
    return results
end

local function getPriorityIndex(typeName)
    for index, name in ipairs(priorityOrder) do
        if name == typeName then return index end
    end
    return math.huge
end

local function chooseTarget()
    if not updateHiveOwnership() then return nil end
    local root = getRoot()
    if not root then return nil end
    local best, bestPriority, bestDistance = nil, math.huge, math.huge
    for _, candidate in ipairs(getEligibleSprouts()) do
        local priority = getPriorityIndex(candidate.type)
        local distance = (candidate.position - root.Position).Magnitude
        if priority < bestPriority or (priority == bestPriority and distance < bestDistance) then
            best, bestPriority, bestDistance = candidate, priority, distance
        end
    end
    return best
end

--==================================================
-- ESP
--==================================================
local function removeESP(sprout)
    local data = Tracked[sprout]
    if not data then return end
    if data.highlight then data.highlight:Destroy() end
    if data.billboard then data.billboard:Destroy() end
    Tracked[sprout] = nil
end

local function createESP(sprout, fieldName, typeName)
    if Tracked[sprout] or not isSprout(sprout) then return end
    local ok, result = pcall(function()
        local highlight = Instance.new("Highlight")
        highlight.Adornee = sprout
        highlight.FillColor = ESP_COLOR
        highlight.OutlineColor = Color3.new(1, 1, 1)
        highlight.FillTransparency = 0.65
        highlight.DepthMode = Enum.HighlightDepthMode.AlwaysOnTop
        highlight.Parent = sprout

        local billboard = Instance.new("BillboardGui")
        billboard.Adornee = sprout
        billboard.Size = UDim2.fromOffset(250, 105)
        billboard.StudsOffset = Vector3.new(0, 4, 0)
        billboard.AlwaysOnTop = true
        billboard.Parent = sprout

        local label = Instance.new("TextLabel")
        label.Size = UDim2.fromScale(1, 1)
        label.BackgroundTransparency = 0.2
        label.BackgroundColor3 = Color3.fromRGB(15, 20, 15)
        label.TextColor3 = Color3.new(1, 1, 1)
        label.TextStrokeTransparency = 0
        label.TextScaled = true
        label.Font = Enum.Font.GothamBold
        label.Parent = billboard

        Tracked[sprout] = {
            highlight = highlight, billboard = billboard, label = label,
            field = fieldName, type = typeName
        }
    end)
    if not ok then warn("[Sprout Finder] ESP error:", result) end
end

local function updateESP(sprout, data)
    if not sprout.Parent then removeESP(sprout) return end
    local root = getRoot()
    local distance = root and (sprout.Position - root.Position).Magnitude or 0
    data.label.Text = data.type .. "\n" .. getBillboardText(sprout) ..
        " | Growth: " .. getGrowth(sprout) .. "\nField: " .. data.field ..
        "\nDistance: " .. string.format("%.1f", distance) .. " studs"
end

local function scan()
    local found = false
    for _, obj in ipairs(SproutFolder:GetChildren()) do
        if isSprout(obj) then
            local fieldName = getSproutField(obj.Position)
            local typeName = getSproutType(obj)
            local matches = isFieldSelected(fieldName) and isTypeSelected(typeName)
            if matches then
                found = true
                if not Tracked[obj] then createESP(obj, fieldName, typeName) end
                local data = Tracked[obj]
                if data then
                    data.field, data.type = fieldName, typeName
                    updateESP(obj, data)
                end
            else
                removeESP(obj)
            end
        end
    end
    for sprout in pairs(Tracked) do
        if not sprout.Parent or not isSprout(sprout) then removeESP(sprout) end
    end
    return found
end

--==================================================
-- PATHFINDING-FIRST MOVEMENT HELPERS (GROUND-PROBED + RELAXED-AGENT RECOVERY)
--==================================================
local function stopMovement()
    movementGeneration += 1
    currentTarget = nil
    movementStatus = "Idle"

    local humanoid, root = getHumanoid(), getRoot()
    if humanoid and root then
        pcall(function()
            humanoid:MoveTo(root.Position)
        end)
    end
end

local function targetIsValid(target)
    return target ~= nil and target.Parent == SproutFolder and isSprout(target)
end

local STRICT_AGENT = {
    AgentRadius = AGENT_RADIUS,
    AgentHeight = AGENT_HEIGHT,
    AgentCanJump = AGENT_CAN_JUMP,
    AgentJumpHeight = AGENT_JUMP_HEIGHT,
    AgentMaxSlope = AGENT_MAX_SLOPE,
    WaypointSpacing = 8
}
local RELAXED_AGENT = {
    AgentRadius = 1,
    AgentHeight = 3,
    AgentCanJump = true,
    AgentJumpHeight = 12,
    AgentMaxSlope = 70,
    WaypointSpacing = 8
}

local function createPath(settings)
    return PathfindingService:CreatePath(settings or STRICT_AGENT)
end

-- Probe around the actual walking surface. Starting from a fixed high point
-- can hit tree canopies/props and incorrectly treat them as the ground.
local function projectToGround(position, target, character, referenceY)
    local params = RaycastParams.new()
    params.FilterType = Enum.RaycastFilterType.Exclude
    local ignored = {character, SproutFolder, target}
    for _, player in ipairs(Players:GetPlayers()) do
        if player.Character then table.insert(ignored, player.Character) end
    end
    params.FilterDescendantsInstances = ignored
    params.IgnoreWater = true
    params.RespectCanCollide = true

    referenceY = referenceY or position.Y
    local origin = Vector3.new(position.X, referenceY + 20, position.Z)
    local result = workspace:Raycast(origin, Vector3.new(0, -120, 0), params)
    if not result or math.abs(result.Position.Y - referenceY) > 30 then
        return nil
    end

    local root = character and character:FindFirstChild("HumanoidRootPart")
    local humanoid = character and character:FindFirstChildOfClass("Humanoid")
    if not root or not humanoid then return nil end

    local rootHeight = humanoid.HipHeight + root.Size.Y / 2
    return result.Position + Vector3.new(0, rootHeight + 0.15, 0)
end

-- Generate approach points around the Sprout, rather than routing to its
-- elevated center. Multiple radii help when the nearest side is obstructed.
local function getApproachPositions(targetPosition, rootPosition)
    local candidates = {}
    local radii = {9, 14, 19}

    for index = 0, 7 do
        local angle = (math.pi * 2 * index) / 8
        local direction = Vector3.new(math.cos(angle), 0, math.sin(angle))

        for _, radius in ipairs(radii) do
            table.insert(candidates, targetPosition + direction * radius)
        end
    end

    table.sort(candidates, function(a, b)
        local da = (Vector3.new(a.X, rootPosition.Y, a.Z) - rootPosition).Magnitude
        local db = (Vector3.new(b.X, rootPosition.Y, b.Z) - rootPosition).Magnitude
        return da < db
    end)

    return candidates
end

local function computePath(startPosition, endPosition, settings)
    local path = createPath(settings)
    local ok, err = pcall(function()
        path:ComputeAsync(startPosition, endPosition)
    end)
    if not ok then return nil, "Compute error: " .. tostring(err) end
    if path.Status ~= Enum.PathStatus.Success then
        return nil, tostring(path.Status)
    end
    local waypoints = path:GetWaypoints()
    if #waypoints < 2 then return nil, "Insufficient waypoints" end
    return path, nil
end

-- Test every nearby grounded destination and select the
-- route with the lowest waypoint-distance cost.
local function findApproachPath(root, target)
    local character = getCharacter()
    if not character then return nil, nil, "Character unavailable" end

    local humanoid = getHumanoid()
    local waited = 0
    while humanoid and humanoid.FloorMaterial == Enum.Material.Air and waited < 1.5 do
        task.wait(0.05)
        waited += 0.05
    end
    if not root.Parent then return nil, nil, "Character unavailable" end

    local referenceY = math.max(root.Position.Y, target.Position.Y)
    local candidates = getApproachPositions(target.Position, root.Position)
    local grounded, lastError = {}, "No reachable ground position"
    local bestPath, bestWaypoints, bestCost = nil, nil, math.huge
    local straightDistance = (Vector3.new(root.Position.X, 0, root.Position.Z) -
        Vector3.new(target.Position.X, 0, target.Position.Z)).Magnitude

    -- Try all approach directions with the normal agent, then retry valid
    -- endpoints using a smaller agent for narrow flower-field passages.
    for index = 1, #candidates do
        if not targetIsValid(target) then return nil, nil, "Target disappeared" end
        local goal = projectToGround(candidates[index], target, character, referenceY)
        if goal then
            local duplicate = false
            for _, old in ipairs(grounded) do
                if (old - goal).Magnitude < 3 then duplicate = true break end
            end
            if not duplicate then
                table.insert(grounded, goal)
                local path, err = computePath(root.Position, goal, STRICT_AGENT)
                if path then
                    local waypoints, cost = path:GetWaypoints(), 0
                    for j = 2, #waypoints do
                        cost += (waypoints[j].Position - waypoints[j - 1].Position).Magnitude
                    end
                    if cost < bestCost then
                        bestPath, bestWaypoints, bestCost = path, waypoints, cost
                    end
                    if cost <= math.max(straightDistance, 6) * 1.3 then
                        return path, waypoints, nil
                    end
                else
                    lastError = err or lastError
                end
            end
        end
    end
    if bestPath then return bestPath, bestWaypoints, nil end

    for index = 1, math.min(8, #grounded) do
        if not targetIsValid(target) then return nil, nil, "Target disappeared" end
        local path, err = computePath(root.Position, grounded[index], RELAXED_AGENT)
        if path then return path, path:GetWaypoints(), nil end
        lastError = err or lastError
    end

    -- Long-distance route recovery: walk a reachable 25-stud segment toward
    -- the target, then let the controller recompute from the new position.
    local offset = target.Position - root.Position
    local flat = Vector3.new(offset.X, 0, offset.Z)
    if flat.Magnitude > 35 then
        local step = root.Position + flat.Unit * 25
        local goal = projectToGround(step, target, character, root.Position.Y)
        if goal then
            local path, err = computePath(root.Position, goal, RELAXED_AGENT)
            if path then return path, path:GetWaypoints(), nil end
            lastError = err or lastError
        end
    end
    return nil, nil, lastError
end

local function moveToWaypoint(humanoid, root, waypoint, generation, target)
    if generation ~= movementGeneration then
        return false, "Cancelled"
    end

    if waypoint.Action == Enum.PathWaypointAction.Jump then
        humanoid.Jump = true
        pcall(function()
            humanoid:ChangeState(Enum.HumanoidStateType.Jumping)
        end)
    end

    humanoid:MoveTo(waypoint.Position)

    local initialDistance = (root.Position - waypoint.Position).Magnitude
    local speed = math.max(humanoid.WalkSpeed, 8)
    local timeout = math.clamp(initialDistance / speed * 3 + 3, 5, 20)
    local started = os.clock()
    local progressPosition = root.Position
    local progressTime = started

    while os.clock() - started < timeout do
        if generation ~= movementGeneration then
            return false, "Cancelled"
        end
        if not root.Parent or humanoid.Health <= 0 then
            return false, "Character unavailable"
        end
        if not targetIsValid(target) then
            return false, "Target lost"
        end

        if (root.Position - waypoint.Position).Magnitude <= WAYPOINT_REACHED_DISTANCE then
            return true
        end

        if (root.Position - progressPosition).Magnitude >= 1.25 then
            progressPosition = root.Position
            progressTime = os.clock()
        elseif os.clock() - progressTime >= STUCK_TIMEOUT then
            return false, "Stuck at waypoint"
        end

        task.wait(0.1)
    end

    return false, "Waypoint timeout"
end

--==================================================
-- RAYCAST STEERING FALLBACK
-- Used only when PathfindingService cannot find a route or repeated routes stall.
-- It probes knee/head height, checks side clearance, commits to detours briefly,
-- and smooths steering to avoid oscillating against the same obstacle.
--==================================================
local STEER_PROBE_LENGTH = 8
local STEER_SIDE_PROBE_LENGTH = 5
local STEER_SIDE_ANGLE = 25
local STEER_ANGLES = {0, 30, 60, 90, 120, 150}
local STEER_COMMIT_TIME = 0.9
local STEER_SIDE_MEMORY = 2.0
local STEER_SMOOTHING = 0.35

local function directWalk(humanoid, root, target, generation)
    -- The local character must be excluded from steering raycasts. Without this,
    -- the rays can detect the player's own body/accessories as an obstacle and
    -- prevent the fallback from selecting a clear direction.
    local ignore = {SproutFolder, target}
    local character = getCharacter()
    if character then
        table.insert(ignore, character)
    end
    for _, plr in ipairs(Players:GetPlayers()) do
        if plr.Character then table.insert(ignore, plr.Character) end
    end
    local params = RaycastParams.new()
    params.FilterType = Enum.RaycastFilterType.Exclude
    params.FilterDescendantsInstances = ignore
    params.IgnoreWater = true
    params.RespectCanCollide = true

    local function rotate(vector, degrees)
        return CFrame.Angles(0, math.rad(degrees), 0):VectorToWorldSpace(vector)
    end
    local function hit(direction, height, length)
        return workspace:Raycast(
            root.Position + Vector3.new(0, height, 0), direction * length, params
        ) ~= nil
    end
    local function lane(direction)
        return hit(direction, -1.5, STEER_PROBE_LENGTH),
               hit(direction, 1.5, STEER_PROBE_LENGTH)
    end
    local function laneClear(direction)
        local low, high = lane(direction)
        if low or high then return false end
        if hit(rotate(direction, STEER_SIDE_ANGLE), 0, STEER_SIDE_PROBE_LENGTH) then
            return false
        end
        if hit(rotate(direction, -STEER_SIDE_ANGLE), 0, STEER_SIDE_PROBE_LENGTH) then
            return false
        end
        return true
    end

    local started = os.clock()
    local lastPosition, lastProgress = root.Position, started
    local commitDirection, commitUntil = nil, 0
    local preferredSide, preferredUntil = nil, 0
    local heading

    while os.clock() - started < 10 do
        if generation ~= movementGeneration then return false, "Cancelled" end
        if not root.Parent or humanoid.Health <= 0 then
            return false, "Character unavailable"
        end
        if not targetIsValid(target) then return false, "Target lost" end

        local offset = target.Position - root.Position
        local toTarget = Vector3.new(offset.X, 0, offset.Z)
        if toTarget.Magnitude <= TARGET_REACHED_DISTANCE then return true, "Near" end
        toTarget = toTarget.Unit
        heading = heading or toTarget

        local now = os.clock()
        if preferredSide and now > preferredUntil then preferredSide = nil end
        local desired
        if commitDirection and now < commitUntil then
            desired = commitDirection
        else
            commitDirection = nil
            local jumpNow = false
            for _, degrees in ipairs(STEER_ANGLES) do
                local sides = degrees == 0 and {1} or
                    (preferredSide and {preferredSide, -preferredSide} or {1, -1})
                for _, side in ipairs(sides) do
                    local direction = rotate(toTarget, degrees * side)
                    if laneClear(direction) then
                        desired = direction
                        if degrees ~= 0 then
                            commitDirection = direction
                            commitUntil = now + STEER_COMMIT_TIME
                            preferredSide = side
                            preferredUntil = now + STEER_SIDE_MEMORY
                        end
                        break
                    end
                    if degrees == 0 then
                        local low, high = lane(direction)
                        if low and not high then
                            desired, jumpNow = direction, true
                            break
                        end
                    end
                end
                if desired then break end
            end
            if not desired then
                local side = preferredSide or 1
                desired = rotate(toTarget, 150 * side)
                commitDirection, commitUntil = desired, now + STEER_COMMIT_TIME
                preferredSide, preferredUntil = side, now + STEER_SIDE_MEMORY
            end
            if jumpNow then humanoid.Jump = true end
        end

        heading = heading * (1 - STEER_SMOOTHING) + desired * STEER_SMOOTHING
        heading = heading.Magnitude > 0.1 and heading.Unit or desired
        humanoid:MoveTo(root.Position + heading * 12)

        if (root.Position - lastPosition).Magnitude >= 1 then
            lastPosition, lastProgress = root.Position, now
        elseif now - lastProgress >= 0.8 then
            humanoid.Jump = true
            local side = -(preferredSide or 1)
            preferredSide, preferredUntil = side, now + STEER_SIDE_MEMORY
            commitDirection = rotate(toTarget, 90 * side)
            commitUntil = now + 1.2
            lastProgress = now
        end
        task.wait(0.1)
    end
    return false, "Steering timeout"
end

--==================================================
-- PATHFINDING-FIRST MOVEMENT CONTROLLER
--==================================================
local function startMovingTo(target)
    if not targetIsValid(target) then return end
    if not updateHiveOwnership() then
        movementStatus = "Waiting for hive"
        return
    end
    if currentTarget == target then return end

    movementGeneration += 1
    local generation = movementGeneration
    currentTarget = target
    movementStatus = "Calculating path"

    task.spawn(function()
        local ok, err = xpcall(function()
            local lastTargetPosition = nil
            local activeBlockedConnection = nil
            local pathBlocked = false
            local currentWaypointIndex = 2

            local function disconnectBlocked()
                if activeBlockedConnection then
                    activeBlockedConnection:Disconnect()
                    activeBlockedConnection = nil
                end
            end

            while generation == movementGeneration do
                if not updateHiveOwnership() then
                    movementStatus = "Waiting for hive"
                    break
                end

                local humanoid, root = getHumanoid(), getRoot()
                if not humanoid or not root or humanoid.Health <= 0 then
                    movementStatus = "Waiting for character"
                    break
                end

                if not targetIsValid(target) then
                    movementStatus = "Target lost"
                    break
                end

                if Vector3.new(root.Position.X - target.Position.X, 0, root.Position.Z - target.Position.Z).Magnitude <= TARGET_REACHED_DISTANCE then
                    humanoid:MoveTo(root.Position)
                    movementStatus = "Reached target"
                    break
                end

                local targetMoved = lastTargetPosition ~= nil and
                    (target.Position - lastTargetPosition).Magnitude > TARGET_REPATH_DISTANCE

                -- A route is always computed before issuing movement. Recompute
                -- after a blocked path, target movement, or failed waypoint.
                if lastTargetPosition == nil or targetMoved or pathBlocked then
                    disconnectBlocked()
                    pathBlocked = false
                    movementStatus = "Calculating obstacle-avoiding path"

                    local path, waypoints, pathError = findApproachPath(root, target)
                    if generation ~= movementGeneration then break end
                    if not targetIsValid(target) then
                        movementStatus = "Target lost"
                        break
                    end

                    if not path then
                        movementStatus = "No route (" .. tostring(pathError) .. "); steering around obstacles"
                        lastTargetPosition = nil
                        local walked, walkReason = directWalk(humanoid, root, target, generation)
                        if generation ~= movementGeneration then break end
                        if not targetIsValid(target) then
                            movementStatus = "Target lost"
                            break
                        end
                        if walked then
                            -- Re-evaluate distance and compute a fresh route if still outside range.
                            movementStatus = "Rechecking route"
                        else
                            movementStatus = "Retrying path: " .. tostring(walkReason)
                            task.wait(PATH_RETRY_DELAY)
                        end
                    else
                        lastTargetPosition = target.Position
                        currentWaypointIndex = 2

                        activeBlockedConnection = path.Blocked:Connect(function(blockedIndex)
                            if blockedIndex >= currentWaypointIndex then
                                pathBlocked = true
                            end
                        end)

                        movementStatus = "Following path"
                        local routeFailed = false
                        local failureReason = nil

                        for waypointIndex = 2, #waypoints do
                            if generation ~= movementGeneration then break end
                            if not targetIsValid(target) then
                                routeFailed = true
                                failureReason = "Target lost"
                                break
                            end
                            if pathBlocked then
                                routeFailed = true
                                failureReason = "Path blocked"
                                break
                            end

                            currentWaypointIndex = waypointIndex

                            if (target.Position - lastTargetPosition).Magnitude >
                                TARGET_REPATH_DISTANCE then
                                routeFailed = true
                                failureReason = "Target moved"
                                break
                            end

                            local reached, reason = moveToWaypoint(
                                humanoid, root, waypoints[waypointIndex],
                                generation, target
                            )

                            if not reached then
                                if reason == "Cancelled" then break end
                                routeFailed = true
                                failureReason = reason
                                break
                            end
                        end

                        disconnectBlocked()
                        if generation ~= movementGeneration then break end

                        if not targetIsValid(target) then
                            movementStatus = "Target lost"
                            break
                        end

                        if Vector3.new(root.Position.X - target.Position.X, 0, root.Position.Z - target.Position.Z).Magnitude <= TARGET_REACHED_DISTANCE then
                            humanoid:MoveTo(root.Position)
                            movementStatus = "Reached target"
                            break
                        end

                        -- Whether the route failed or simply ended short of
                        -- the Sprout, discard it and calculate a fresh route.
                        lastTargetPosition = nil
                        if routeFailed then
                            movementStatus = "Replanning: " .. tostring(failureReason)
                            if failureReason == "Stuck at waypoint" or failureReason == "Waypoint timeout" then
                                movementStatus = "Stuck - steering around obstacle"
                                directWalk(humanoid, root, target, generation)
                                if generation ~= movementGeneration then break end
                            end
                            task.wait(0.15)
                        end
                    end
                else
                    task.wait(0.15)
                end
            end

            disconnectBlocked()
        end, debug.traceback)

        if not ok then
            warn("[Sprout Movement] " .. tostring(err))
            if generation == movementGeneration then
                movementStatus = "Movement error"
            end
        end

        if generation == movementGeneration then
            if movementStatus == "Reached target" and targetIsValid(target) then
                currentTarget = target
            else
                currentTarget = nil
                if movementStatus ~= "Waiting for hive" and
                    movementStatus ~= "Waiting for character" and
                    movementStatus ~= "Target lost" and
                    movementStatus ~= "Movement error" then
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
            local targetData = chooseTarget()
            if targetData then
                if currentTarget ~= targetData.instance then
                    startMovingTo(targetData.instance)
                elseif movementStatus == "Reached target" then
                    local root = getRoot()
                    if root and (root.Position - targetData.instance.Position).Magnitude > TARGET_REACHED_DISTANCE then
                        currentTarget = nil
                        startMovingTo(targetData.instance)
                    end
                end
            else
                if currentTarget then stopMovement() end
                movementStatus = "No eligible Sprout"
            end
        else
            if currentTarget then stopMovement() end
            movementStatus = "Waiting for hive"
        end
        task.wait(MOVEMENT_UPDATE_RATE)
    end
end)

--==================================================
-- HTTP SERVER SEARCH
--==================================================
local function getServers()
    local url = "https://games.roblox.com/v1/games/" .. PlaceId ..
        "/servers/Public?sortOrder=Asc&limit=100"
    local requestFunction =
        (typeof(request) == "function" and request) or
        (typeof(http_request) == "function" and http_request) or
        (typeof(syn) == "table" and typeof(syn.request) == "function" and syn.request) or
        (typeof(fluxus) == "table" and typeof(fluxus.request) == "function" and fluxus.request)

    local body
    if requestFunction then
        local response = requestFunction({Url = url, Method = "GET"})
        if not response then error("HTTP request returned no response") end
        local status = response.StatusCode or response.Status
        if status and tonumber(status) ~= 200 then error("HTTP status: " .. tostring(status)) end
        body = response.Body or response.body
    elseif typeof(game.HttpGet) == "function" then
        body = game:HttpGet(url)
    else
        error("No supported HTTP request method found")
    end
    if type(body) ~= "string" or body == "" then error("Empty server-list response") end
    local decoded = HttpService:JSONDecode(body)
    if type(decoded) ~= "table" or type(decoded.data) ~= "table" then
        error("Invalid server-list response")
    end
    return decoded.data
end

--==================================================
-- SERVER HOP
--==================================================
local function hopToRandomServer(force, resetAfterLoot)
    if hopping then return end
    if not force and not updateHiveOwnership() then
        notify("Waiting for a hive before automatic hopping.")
        return
    end
    if not force and not autoHoppingEnabled then return end
    if not force and scan() then
        noSproutSince = os.clock()
        lootGraceActive = false
        return
    end

    hopping = true
    notify("Searching for a random server...")
    task.spawn(function()
        local ok, servers = pcall(getServers)
        if not ok then
            notify("Server search failed: " .. tostring(servers))
            hopping = false
            noSproutSince = os.clock()
            return
        end
        if not force and not autoHoppingEnabled then
            hopping = false
            notify("Automatic hopping stopped.")
            return
        end

        local candidates = {}
        for _, server in ipairs(servers) do
            if server.id and server.id ~= game.JobId and server.playing and
                server.maxPlayers and server.playing < server.maxPlayers then
                table.insert(candidates, server)
            end
        end
        if #candidates == 0 then
            notify("No available servers found.")
            hopping = false
            noSproutSince = os.clock()
            return
        end

        local targetServer = candidates[math.random(1, #candidates)]
        if resetAfterLoot then
            if not force and not autoHoppingEnabled then hopping = false return end
            if scan() then
                hopping = false
                noSproutSince = os.clock()
                lootGraceActive = false
                return
            end
            resetCharacter()
        end
        if not force and not autoHoppingEnabled then
            hopping = false
            notify("Automatic hopping stopped.")
            return
        end

        notify("Joining random server...")
        local teleportOK, teleportError = pcall(function()
            TeleportService:TeleportToPlaceInstance(PlaceId, targetServer.id, Player)
        end)
        if not teleportOK then
            notify("Teleport failed: " .. tostring(teleportError))
            hopping = false
            noSproutSince = os.clock()
        end
    end)
end

--==================================================
-- GUI SETUP
--==================================================
local oldGui = CoreGui:FindFirstChild("SproutFinderControls")
if oldGui then oldGui:Destroy() end

local screen = Instance.new("ScreenGui")
screen.Name = "SproutFinderControls"
screen.ResetOnSpawn = false
screen.Parent = CoreGui

local function addCorner(object, radius)
    local corner = Instance.new("UICorner")
    corner.CornerRadius = UDim.new(0, radius or 8)
    corner.Parent = object
end

local function makeButton(parent, name, text, size, position, color)
    local button = Instance.new("TextButton")
    button.Name = name
    button.Size = size
    button.Position = position
    button.BackgroundColor3 = color or Color3.fromRGB(35, 120, 65)
    button.TextColor3 = Color3.new(1, 1, 1)
    button.Text = text
    button.TextSize = 14
    button.Font = Enum.Font.GothamBold
    button.Parent = parent
    addCorner(button, 8)
    return button
end

local hopButton = makeButton(screen, "FindRandomServer", "HOP NOW",
    UDim2.fromOffset(190, 42), UDim2.new(1, -12, 0, 12))
hopButton.AnchorPoint = Vector2.new(1, 0)

local timerLabel = Instance.new("TextLabel")
timerLabel.Name = "AutoHopTimer"
timerLabel.Size = UDim2.fromOffset(190, 38)
timerLabel.AnchorPoint = Vector2.new(1, 0)
timerLabel.Position = UDim2.new(1, -12, 0, 60)
timerLabel.BackgroundColor3 = Color3.fromRGB(20, 25, 20)
timerLabel.BackgroundTransparency = 0.1
timerLabel.TextColor3 = Color3.fromRGB(130, 255, 150)
timerLabel.TextSize = 13
timerLabel.Font = Enum.Font.GothamBold
timerLabel.Text = "CHECKING HIVE..."
timerLabel.Parent = screen
addCorner(timerLabel, 8)

local movementLabel = Instance.new("TextLabel")
movementLabel.Name = "MovementStatus"
movementLabel.Size = UDim2.fromOffset(190, 34)
movementLabel.AnchorPoint = Vector2.new(1, 0)
movementLabel.Position = UDim2.new(1, -12, 0, 102)
movementLabel.BackgroundColor3 = Color3.fromRGB(20, 25, 20)
movementLabel.BackgroundTransparency = 0.1
movementLabel.TextColor3 = Color3.fromRGB(150, 210, 255)
movementLabel.TextSize = 12
movementLabel.Font = Enum.Font.GothamBold
movementLabel.Text = "MOVEMENT: IDLE"
movementLabel.Parent = screen
addCorner(movementLabel, 8)

local stopButton = makeButton(screen, "StopButton", "STOP",
    UDim2.fromOffset(112, 42), UDim2.new(1, -244, 0, 144), Color3.fromRGB(160, 55, 55))
local menuButton = makeButton(screen, "MenuButton", "MENU",
    UDim2.fromOffset(112, 42), UDim2.new(1, -124, 0, 144), Color3.fromRGB(45, 80, 145))

--==================================================
-- SETTINGS MENU
--==================================================
local menu = Instance.new("Frame")
menu.Name = "SproutSettingsMenu"
menu.Size = UDim2.new(0.9, 0, 0, 460)
menu.Position = UDim2.fromScale(0.5, 0.5)
menu.AnchorPoint = Vector2.new(0.5, 0.5)
menu.BackgroundColor3 = Color3.fromRGB(24, 28, 35)
menu.Visible = false
menu.Parent = screen
addCorner(menu, 12)

local menuTitle = Instance.new("TextLabel")
menuTitle.Size = UDim2.new(1, -20, 0, 35)
menuTitle.Position = UDim2.fromOffset(10, 8)
menuTitle.BackgroundTransparency = 1
menuTitle.Text = "SPROUT FINDER SETTINGS"
menuTitle.TextColor3 = Color3.new(1, 1, 1)
menuTitle.Font = Enum.Font.GothamBold
menuTitle.TextSize = 17
menuTitle.Parent = menu

local fieldTab = makeButton(menu, "FieldsTab", "FIELDS",
    UDim2.new(0.31, -5, 0, 36), UDim2.new(0, 10, 0, 48), Color3.fromRGB(45, 110, 70))
local typeTab = makeButton(menu, "TypesTab", "TYPES",
    UDim2.new(0.31, -5, 0, 36), UDim2.new(0.345, 0, 0, 48), Color3.fromRGB(75, 65, 105))
local priorityTab = makeButton(menu, "PriorityTab", "PRIORITY",
    UDim2.new(0.31, -5, 0, 36), UDim2.new(0.69, -5, 0, 48), Color3.fromRGB(100, 75, 45))
local allButton = makeButton(menu, "SelectAll", "ALL FIELDS",
    UDim2.new(0.48, 0, 0, 34), UDim2.new(0, 10, 0, 92), Color3.fromRGB(35, 120, 65))
local closeButton = makeButton(menu, "CloseMenu", "CLOSE",
    UDim2.new(0.48, 0, 0, 34), UDim2.new(0.52, -10, 0, 92), Color3.fromRGB(130, 55, 55))

local selectionList = Instance.new("ScrollingFrame")
selectionList.Name = "SelectionList"
selectionList.Size = UDim2.new(1, -20, 1, -145)
selectionList.Position = UDim2.fromOffset(10, 135)
selectionList.BackgroundColor3 = Color3.fromRGB(17, 20, 26)
selectionList.BorderSizePixel = 0
selectionList.ScrollBarThickness = 5
selectionList.CanvasSize = UDim2.new(0, 0, 0, 0)
selectionList.Parent = menu
addCorner(selectionList, 8)

local listLayout = Instance.new("UIGridLayout")
listLayout.CellSize = UDim2.new(0.5, -6, 0, 38)
listLayout.CellPadding = UDim2.fromOffset(6, 6)
listLayout.SortOrder = Enum.SortOrder.LayoutOrder
listLayout.Parent = selectionList
listLayout:GetPropertyChangedSignal("AbsoluteContentSize"):Connect(function()
    selectionList.CanvasSize = UDim2.new(0, 0, 0, listLayout.AbsoluteContentSize.Y + 8)
end)

local activeTab = "FIELDS"
local fieldRows, typeRows, priorityRows = {}, {}, {}

local function clearRows()
    for _, child in ipairs(selectionList:GetChildren()) do
        if child ~= listLayout then child:Destroy() end
    end
    table.clear(fieldRows)
    table.clear(typeRows)
    table.clear(priorityRows)
end

local function updateMenuButtons()
    fieldTab.BackgroundColor3 = activeTab == "FIELDS" and Color3.fromRGB(45,110,70) or Color3.fromRGB(55,55,70)
    typeTab.BackgroundColor3 = activeTab == "TYPES" and Color3.fromRGB(100,70,130) or Color3.fromRGB(55,55,70)
    priorityTab.BackgroundColor3 = activeTab == "PRIORITY" and Color3.fromRGB(140,95,45) or Color3.fromRGB(65,55,45)
    allButton.Visible = activeTab ~= "PRIORITY"
    allButton.Text = activeTab == "FIELDS" and "ALL FIELDS" or "ALL TYPES"
    listLayout.CellSize = activeTab == "PRIORITY"
        and UDim2.new(1, -8, 0, 42)
        or UDim2.new(0.5, -6, 0, 38)
end

local function updateFieldRows()
    for name, row in pairs(fieldRows) do
        local checked = allFieldsSelected or selectedFields[name]
        row.Text = (checked and "[✓] " or "[ ] ") .. name
        row.BackgroundColor3 = checked and Color3.fromRGB(40,105,65) or Color3.fromRGB(45,50,60)
    end
end

local function updateTypeRows()
    for name, row in pairs(typeRows) do
        local checked = allTypesSelected or selectedTypes[name]
        row.Text = (checked and "[✓] " or "[ ] ") .. name
        row.BackgroundColor3 = checked and Color3.fromRGB(100,65,130) or Color3.fromRGB(45,50,60)
    end
end

local function rebuildFieldList()
    clearRows()
    for index, name in ipairs(availableFields) do
        local row = Instance.new("TextButton")
        row.Name = "Field_" .. index
        row.LayoutOrder = index
        row.BackgroundColor3 = Color3.fromRGB(45,50,60)
        row.TextColor3 = Color3.new(1,1,1)
        row.TextSize = 12
        row.Font = Enum.Font.Gotham
        row.TextXAlignment = Enum.TextXAlignment.Left
        row.Parent = selectionList
        addCorner(row, 6)
        row.Activated:Connect(function()
            if allFieldsSelected then
                allFieldsSelected = false
                for _, fieldName in ipairs(availableFields) do selectedFields[fieldName] = true end
            end
            selectedFields[name] = not selectedFields[name]
            updateFieldRows()
            saveSettings()
            noSproutSince, previouslyFound, lootGraceActive = os.clock(), false, false
        end)
        fieldRows[name] = row
    end
    updateFieldRows()
end

local function rebuildTypeList()
    clearRows()
    for index, name in ipairs(sproutTypes) do
        local row = Instance.new("TextButton")
        row.Name = "Type_" .. index
        row.LayoutOrder = index
        row.BackgroundColor3 = Color3.fromRGB(45,50,60)
        row.TextColor3 = Color3.new(1,1,1)
        row.TextSize = 13
        row.Font = Enum.Font.Gotham
        row.TextXAlignment = Enum.TextXAlignment.Left
        row.Parent = selectionList
        addCorner(row, 6)
        row.Activated:Connect(function()
            if allTypesSelected then
                allTypesSelected = false
                for _, typeName in ipairs(sproutTypes) do selectedTypes[typeName] = true end
            end
            selectedTypes[name] = not selectedTypes[name]
            updateTypeRows()
            saveSettings()
            noSproutSince, previouslyFound, lootGraceActive = os.clock(), false, false
        end)
        typeRows[name] = row
    end
    updateTypeRows()
end

local function rebuildPriorityList()
    clearRows()
    for index, name in ipairs(priorityOrder) do
        local row = Instance.new("Frame")
        row.Name = "Priority_" .. index
        row.LayoutOrder = index
        row.BackgroundColor3 = Color3.fromRGB(65,55,43)
        row.Parent = selectionList
        addCorner(row, 6)

        local label = Instance.new("TextLabel")
        label.BackgroundTransparency = 1
        label.Position = UDim2.fromOffset(8, 0)
        label.Size = UDim2.new(1, -104, 1, 0)
        label.Font = Enum.Font.GothamBold
        label.TextSize = 12
        label.TextColor3 = Color3.new(1,1,1)
        label.TextXAlignment = Enum.TextXAlignment.Left
        label.Text = string.format("%d. %s", index, name)
        label.Parent = row

        local up = makeButton(row, "MoveUp", "▲", UDim2.fromOffset(38,30), UDim2.new(1,-88,0.5,-15), Color3.fromRGB(45,110,70))
        local down = makeButton(row, "MoveDown", "▼", UDim2.fromOffset(38,30), UDim2.new(1,-44,0.5,-15), Color3.fromRGB(130,85,40))
        up.TextSize, down.TextSize = 15, 15

        local function movePriority(delta)
            local currentIndex
            for i, typeName in ipairs(priorityOrder) do
                if typeName == name then currentIndex = i break end
            end
            if not currentIndex then return end
            local newIndex = currentIndex + delta
            if newIndex < 1 or newIndex > #priorityOrder then return end
            priorityOrder[currentIndex], priorityOrder[newIndex] = priorityOrder[newIndex], priorityOrder[currentIndex]
            saveSettings()
            rebuildPriorityList()
        end
        up.Activated:Connect(function() movePriority(-1) end)
        down.Activated:Connect(function() movePriority(1) end)
        priorityRows[name] = row
    end
end

local function showTab(tabName)
    activeTab = tabName
    clearRows()
    updateMenuButtons()
    if activeTab == "FIELDS" then
        rebuildFieldList()
    elseif activeTab == "TYPES" then
        rebuildTypeList()
    else
        rebuildPriorityList()
    end
end

fieldTab.Activated:Connect(function() showTab("FIELDS") end)
typeTab.Activated:Connect(function() showTab("TYPES") end)
priorityTab.Activated:Connect(function() showTab("PRIORITY") end)

allButton.Activated:Connect(function()
    if activeTab == "FIELDS" then
        allFieldsSelected = true
        table.clear(selectedFields)
        updateFieldRows()
    elseif activeTab == "TYPES" then
        allTypesSelected = true
        table.clear(selectedTypes)
        updateTypeRows()
    end
    saveSettings()
    noSproutSince, previouslyFound, lootGraceActive = os.clock(), false, false
end)

menuButton.Activated:Connect(function()
    menu.Visible = not menu.Visible
    if menu.Visible then showTab(activeTab) end
end)
closeButton.Activated:Connect(function() menu.Visible = false end)

--==================================================
-- STOP / RESUME, MANUAL HOP, TELEPORT FAILURES
--==================================================
local function updateStopButton()
    if autoHoppingEnabled then
        stopButton.Text = "STOP"
        stopButton.BackgroundColor3 = Color3.fromRGB(160,55,55)
    else
        stopButton.Text = "RESUME"
        stopButton.BackgroundColor3 = Color3.fromRGB(35,125,65)
    end
end

stopButton.Activated:Connect(function()
    autoHoppingEnabled = not autoHoppingEnabled
    noSproutSince = os.clock()
    lootGraceActive = false
    local ok, found = pcall(scan)
    previouslyFound = ok and found or false
    updateStopButton()
    notify(autoHoppingEnabled and "Automatic server hopping resumed." or "Automatic hopping stopped. ESP remains active.")
end)

hopButton.Activated:Connect(function() hopToRandomServer(true, false) end)

TeleportService.TeleportInitFailed:Connect(function(player, result, errorMessage)
    if player == Player then
        hopping = false
        noSproutSince = os.clock()
        notify("Teleport failed: " .. tostring(errorMessage))
    end
end)

--==================================================
-- INITIALIZE
--==================================================
loadFieldZones()
showTab("FIELDS")
updateStopButton()
notify("Sprout Finder loaded. Checking hive ownership...")

--==================================================
-- AUTOMATIC SERVER HOP LOOP
--==================================================
task.spawn(function()
    noSproutSince = os.clock()
    while isCurrentRun() do
        local ok, found = pcall(scan)
        if ok then
            local ownsHive = updateHiveOwnership()
            if not ownsHive then
                timerLabel.Text = hiveStatus
                previouslyFound = found
                noSproutSince = os.clock()
                lootGraceActive = false
            elseif not autoHoppingEnabled then
                previouslyFound = found
                noSproutSince = os.clock()
                lootGraceActive = false
                timerLabel.Text = "AUTO HOP: STOPPED"
            else
                if found then
                    noSproutSince = os.clock()
                    lootGraceActive = false
                elseif previouslyFound then
                    noSproutSince = os.clock()
                    lootGraceActive = true
                    notify("Matching Sprout disappeared! 30 seconds to loot.")
                end
                previouslyFound = found

                if found then
                    timerLabel.Text = "SPROUT FOUND - STAYING"
                elseif hopping then
                    timerLabel.Text = "JOINING SERVER..."
                else
                    local waitTime = lootGraceActive and POST_SPROUT_LOOT_TIME or AUTO_HOP_DELAY
                    local elapsed = os.clock() - noSproutSince
                    local remaining = math.max(0, math.ceil(waitTime - elapsed))
                    timerLabel.Text = (lootGraceActive and "LOOT TIME: " or "NEXT HOP: ") .. remaining .. "s"
                    if remaining <= 0 then
                        local shouldReset = lootGraceActive
                        lootGraceActive = false
                        hopToRandomServer(false, shouldReset)
                    end
                end
            end
        else
            timerLabel.Text = "SCANNER ERROR"
            warn("[Sprout Finder] Scan error:", found)
        end
        movementLabel.Text = "MOVEMENT: " .. movementStatus
        task.wait(REFRESH_RATE)
    end
end)

notify("Sprout Finder initialized!")
