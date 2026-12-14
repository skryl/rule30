p='ready15/dual.py'
s=open(p).read()
w=[int(z.strip()[::-1],2)for z in open('words15.txt')]
words=''.join('    '+', '.join('0x%08X'%v for v in w[i:i+6])+',\n' for i in range(0,256,6))
s=s[:s.index('WORDS = (')]+ 'WORDS = (\n'+words+s[s.index(')\n\n# The two opcodes'):]
open(p,'w').write(s)
