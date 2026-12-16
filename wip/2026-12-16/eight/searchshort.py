from track_duet import *
for i in range(200):
 west = format(i,'b')+'100'
 for tape,rules,block in [('1',('10','1'),1),('01',('1','1'),1),('1',('10','1'),2)]:
  try:r=replay(mount(west,tape),rules,4,block=block,cutoff=120000)
  except ValueError:continue
  print(west,tape,rules,block,r,flush=True)
