<#
Starts the game and opens it in the browser. Leave this window open while playing;
close it, or press Ctrl+C, to stop.

    .\play.ps1                 uses ports 3000 and 8000
    .\play.ps1 -Port 3100      if another program already uses port 3000
#>
param([int]$Port = 3000)

$ErrorActionPreference = 'Stop'
$game = $PSScriptRoot
$ui = Join-Path (Split-Path $game -Parent) 'lean4game'
if (-not (Test-Path (Join-Path $ui 'node_modules'))) {
    Write-Host "The game interface is not installed. Follow PLAY-OFFLINE.md, step 4, first." -ForegroundColor Yellow
    exit 1
}

$env:CLIENT_PORT = "$Port"
$env:PORT = "$($Port + 5000)"

# The interface is written for a public server shared by many players. For one player on
# their own PC its defaults cause needless reloads and refusals, so they are relaxed here.
# Keep three levels loaded (the previous, the current and the next) instead of two, so that
# one step back does not reload the libraries. Each loaded level reserves about 3.5 GB.
$env:LEAN_MAX_OPEN_DOCS = '3'
# Keep Lean running through a pause of up to an hour (default: stopped after 5 minutes).
$env:LEAN_IDLE_MINUTES = '60'
# Give a level five minutes to load before reporting a failure (default: 2 minutes).
$env:LEAN_CHECK_TIMEOUT_MS = '300000'
# Do not refuse to start because other programs fill the memory (default: refuse at 90 %).
$env:MAX_MEMORY_USAGE = '0.98'
$name = (Split-Path $game -Leaf).ToLower()
$address = "http://localhost:$Port/g/local/$name"

Write-Host "Starting the game. It will open at $address"
Write-Host "The first level of each world takes a few seconds to load."

# The interface is used at the revision the game was tested with (PLAY-OFFLINE.md, step 2).
$tested = 'e1945c48b22508715a71f177cf58ccf495435594'
$have = (& git -C $ui rev-parse HEAD 2>$null)
if ($have -ne $tested) {
    Write-Host "Note: the game interface in $ui is not at the tested revision." -ForegroundColor Yellow
    Write-Host "  tested: $tested"
    Write-Host "  found:  $have"
    Write-Host "  To set it: git -C `"$ui`" checkout $tested"
}

# Open the browser only once the interface answers on this PC, and not at all if it never does.
Start-Job -ScriptBlock {
    param($a, $p)
    foreach ($i in 1..90) {
        Start-Sleep -Seconds 2
        $c = New-Object Net.Sockets.TcpClient
        try { $c.Connect('localhost', $p); $c.Close(); Start-Process $a; return } catch { } finally { $c.Dispose() }
    }
} -ArgumentList $address, $Port | Out-Null
# The interface is started so that it answers only to this PC (the address localhost). Its own
# `npm start` would answer to every device on the same network.
$env:HOST = 'localhost'
Push-Location $ui
try {
    & npx concurrently -k -n client,server -c green,blue `
        "npm --workspace client run dev -- --host localhost" `
        "npm --workspace server run dev"
} finally {
    Pop-Location
}
