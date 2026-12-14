from phasesingle import *
import math
def step_period(params,maxwidth=None):
 q,w,a,b=params
 region=maxwidth or 500
 m=(1<<region)-1
 init=sw(q-region,region)^(a<<(region-w))
 x=init|(b<<region)|(sw(2,202)<<(region+1))
 # get powers by natural recurrence using 101*2^i, brute up to 2^14
 offset=region+1;mask=(1<<offset)-1
 n=0
 for i in range(1,2**12+1):
  x=(x&mask)|(sw(2,202)<<offset)
  for t in range(101):x=E(x)
  if (i&(i-1))==0:
   common=region-((x^init)&m).bit_length()
   print(i,common,end='; ')
 print()
if __name__=='__main__':
 for b in [0,1]:
  for q,w,a in [(44,18,38625),(44,18,75489),(4,20,84445),(4,20,85565)]:step_period((q,w,a,b),128)
