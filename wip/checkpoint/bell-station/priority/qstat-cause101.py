exec(open('qstat-pair101.py').read().split('if __name__==')[0])
def seek():
 for t in range(275):
  first=[((d&-d).bit_length()-1)-off+t for r in rows[1:] for d in [r[t]^BG[t]]]
  for j in range(min(first)-100,max(first)+20):
   if (j+10*t)%101 not in [10,32,100]:continue
   k=j+off-t
   f=[fate(r[t]^(1<<k),t)for r in rows]
   bits=''.join(str(r[t]>>k&1)for r in rows)
   if f[3][0]=='L' or (bits in ['0111','0110'] and f[1][0]==f[2][0]=='R'):
    print(t,j,bits,first,f)
if __name__=='__main__':seek()
