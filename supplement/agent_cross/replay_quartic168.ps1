$ErrorActionPreference='Stop'
if (Test-Path -LiteralPath '.\tmp\deps') { $env:PYTHONPATH=(Resolve-Path -LiteralPath '.\tmp\deps').Path }
$env:OMP_NUM_THREADS='1'
$env:OPENBLAS_NUM_THREADS='1'
[System.Diagnostics.Process]::GetCurrentProcess().PriorityClass="Idle"
python -B agent_cross/primitive168.py
if($LASTEXITCODE){throw 'input'}
.\agent_cross\im168.exe agent_cross\prim.in 5 71 1 2345d agent_cross\prim.w agent_cross\primw.rel
if($LASTEXITCODE){throw 'image'}
python -B agent_cross/primitive168.py check
if($LASTEXITCODE){throw 'image check'}
python -B agent_cross/quartic168.py
if($LASTEXITCODE){throw 'square input'}
foreach($case in @(@('quartc',41,24),@('quartd',37,30))){
 $infile='agent_cross\'+$case[0]+'.in'
 $lines=.\tmp\down13.exe $infile 6 $case[1] 1 123456 5 eg:06560
 if($LASTEXITCODE){throw $infile}
 $lines
 if($lines[-1] -ne ('variable 6 unit at weight '+$case[2])){throw $infile}
}
python -B agent_cross/quartic168_cols.py
if($LASTEXITCODE){throw 'column check'}
