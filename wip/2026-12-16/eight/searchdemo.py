from track_duet import *
from itertools import product
west=open('duet-plate.raw').read()
for bits in range(1,6):
 for tape in ('1','11','01','10','00'):
  for rule in product(('', '1','0','01','10'), repeat=2):
   try:r=replay(mount(west,tape),rule,4,block=bits,cutoff=120000)
   except ValueError:continue
   print(bits,tape,rule,r,flush=True)
