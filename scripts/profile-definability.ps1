param(
    [ValidateSet('baseline', 'no-default', 'no-simp', 'no-global-simp', 'structural-simp')]
    [string]$Variant = 'baseline',
    [ValidateRange(1, 10)][int]$Repeat = 3,
    [ValidatePattern('^[A-Za-z][A-Za-z0-9]*$')]
    [string]$Module = 'BooleanDistributivity'
)
$ErrorActionPreference = 'Stop'
$projectRoot = Split-Path $PSScriptRoot -Parent
$toolchain = (Get-Content (Join-Path $projectRoot 'lean-toolchain') -Raw).Trim().Replace('/', '--').Replace(':', '---')
$leanExe = Join-Path $env:USERPROFILE ".elan/toolchains/$toolchain/bin/lean.exe"
if (!(Test-Path $leanExe)) { throw "Missing toolchain: $leanExe" }
$sourcePath = Join-Path $projectRoot "Foundation/FirstOrder/SetTheory/$Module.lean"
$sourceText = Get-Content $sourcePath -Raw
$sourceHash = (Get-FileHash $sourcePath).Hash
# Substitute bare calls directly: overriding an existing Lean macro can silently
# fall back to the original tactic on failure and invalidate regression results.
if ($sourceText -match '\bdefinability\?|\bdefinability\s*\(config') {
    throw 'Configured or suggestion calls need separate instrumentation.'
}
$replacement = switch ($Variant) {
    'baseline' { 'definability' }
    'no-default' { 'aesop (config := { terminal := true }) (rule_sets := [-default, Definability])' }
    'no-simp' { 'aesop (config := { terminal := true, enableSimp := false }) (rule_sets := [Definability])' }
    'no-global-simp' { 'aesop (config := { terminal := true, useDefaultSimpSet := false }) (rule_sets := [Definability])' }
    'structural-simp' { "aesop (config := { terminal := true, useDefaultSimpSet := false }) (rule_sets := [Definability]) (add norm simp [Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ, Matrix.cons_val_succ'])" }
}
$runRoot = Join-Path $projectRoot ('.lake/definability-profile/' + (Get-Date -Format 'yyyyMMdd-HHmmss-fff') + '-' + $Module + '-' + $Variant)
New-Item -ItemType Directory -Path $runRoot | Out-Null
$probePath = Join-Path $runRoot 'Probe.lean'
$probeText = $sourceText
if ($Variant -ne 'baseline') {
    # Preserve attribute blocks such as @[definability]. Imports stay unchanged.
    $pattern = '(?<attribute>@\[[^\]]*\]|\battribute\s*\[[^\]]*\])|(?<call>\bdefinability\b)'
    $probeText = [regex]::Replace($sourceText, $pattern, [System.Text.RegularExpressions.MatchEvaluator]{
        param($match)
        if ($match.Groups['attribute'].Success) { return $match.Value }
        return $replacement
    })
}
[IO.File]::WriteAllText($probePath, $probeText)
$paths = @('polish-cardinality-check', 'perfect-tree-check', 'build/lib/lean') | ForEach-Object { Join-Path $projectRoot ".lake/$_" }
$paths += Get-ChildItem (Join-Path $projectRoot '.lake/packages') -Directory | ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
$oldLeanPath = $env:LEAN_PATH
$records = @()
try {
    $env:LEAN_PATH = $paths -join ';'
    Push-Location $projectRoot
    try {
        for ($run = 1; $run -le $Repeat; $run++) {
            $log = Join-Path $runRoot "run-$run.log"
            $timer = [Diagnostics.Stopwatch]::StartNew()
            & $leanExe -j 1 '-Dprofiler=true' '-Dprofiler.threshold=100' '-Dtrace.profiler=true' '-Dtrace.profiler.threshold=200' $probePath *> $log
            $code = $LASTEXITCODE
            $timer.Stop()
            $record = [pscustomobject]@{ module=$Module; variant=$Variant; instrumentation='direct-substitution-v2'; run=$run; exitCode=$code; wallSeconds=$timer.Elapsed.TotalSeconds; sourceSha256=$sourceHash; probeSha256=(Get-FileHash $probePath).Hash; log=$log }
            $records += $record
            $record | ConvertTo-Json -Compress
            if ($code -ne 0) { break }
        }
    } finally { Pop-Location }
} finally { $env:LEAN_PATH = $oldLeanPath }
$records | ConvertTo-Json | Set-Content (Join-Path $runRoot 'results.json')
if ($records.Where({ $_.exitCode -ne 0 }).Count) { exit 1 }
