import time, subprocess, sys
t0=time.time(); lim=float(sys.argv[1]); seed=int(sys.argv[2])
while time.time()-t0<lim-120:
    subprocess.run(['python3','replay_cells.py','100'],capture_output=True)
    seed+=1
    subprocess.run(['timeout','100','python3','validate_partial.py',str(seed),str(28+seed%10),'20'],capture_output=True)
print('keepalive done')
