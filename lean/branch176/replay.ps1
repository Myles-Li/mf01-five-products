param([string]$Supplement = "$PSScriptRoot/../../supplement")
$ErrorActionPreference = 'Stop'
$from = (Resolve-Path "$Supplement/agent_cross/q4").Path
$to = Join-Path $PSScriptRoot 'work/agent_cross/q4'
New-Item -ItemType Directory -Force -Path $to | Out-Null
foreach($src in ('relative.txt','six.txt','path_1.txt','final.coeff','present.cpp','polymat.cpp','checkall.cpp','verify.py','check_inputs.py','terminal.py')){
 Copy-Item -LiteralPath (Join-Path $from $src) -Destination $to
}
Push-Location "$PSScriptRoot/work"
try{
 python -B agent_cross/q4/check_inputs.py
 if($LASTEXITCODE){throw "Input failure"}
 foreach($u in ('present','polymat','checkall')){
  cl.exe /nologo /O2 /EHsc /arch:AVX2 /std:c++17 /D_CRT_SECURE_NO_WARNINGS "/Fe$u.exe" "/Fo$u.obj" "agent_cross/q4/$u.cpp"
  if($LASTEXITCODE){throw "Compile failure"}
  if($u -eq 'present'){.\present.exe 51}else{& ".\$u.exe"}
  if($LASTEXITCODE){throw "Verifier failure"}
 }
 Get-FileHash agent_cross/q4/*.bin | Format-List
 python -B agent_cross/q4/terminal.py
 if($LASTEXITCODE){throw "Terminal failure"}
}finally{Pop-Location}
