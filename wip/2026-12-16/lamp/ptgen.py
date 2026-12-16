from ptraw import *
def defn(name,typ,func,extra=''):
 s=f'def {name} (g : Fin 8){extra} : {typ} :=\n  match g.val with\n'
 for i,t in enumerate(rec):
  s+='  | '+(str(i)if i<7 else '_')+' => '+func(t)+'\n'
 return s
def single(name,typ,u,v):
 return defn(name,typ,lambda t:f'if b then {u(t)} else {v(t)}',' (b : Bool)')
def runs(t,i):
 a=test(line(t).replace("3 4 2","3 2 4") if t[0]==Y else line(t),i,False)[2]
 return '['+', '.join(f'({m},"{s}")'for _,_,m,s in a)+']'
def module():
 return f"""import Rule30.DrumMirrorInfinite
import Rule30.TwoFeedbackFive

/-! Eight 39-tick blocks. First six follow Tern. Last two return to\nphase zero, copying or complementing the slot bit. -/
namespace Rule30.DrumPitch
open Packet Plan.Packed
open Two.Feedback
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

{defn('cmd','List Nat',lambda t:'['+','.join(map(str,t[0]))+']')}
{single('source','Nat',lambda t:t[1],lambda t:t[2])}
{single('dest','Nat',lambda t:t[3],lambda t:t[4])}
{single('phase','Fin 5',lambda t:phase(t[1]),lambda t:phase(t[2]))}
def pin (g : Fin 8) (b : Bool) := (g.val==0 && b)
def lamp (g : Fin 8) (b : Bool) := (if g.val==7 then !b else !pin g b && phase g b==4)
def goal (g : Fin 8) (b : Bool) : Fin 5 :=\n  if g.val<6 then Five.act (pin g b) (phase g b) else 0

{single('bounds','DrumMirror.Rail.Bounds',lambda t:runs(t,0),lambda t:runs(t,1))}
def launch (g : Fin 8) (b : Bool) := evolve (join 1 19 (cmd g).head! (source g b)) 8

theorem length : ∀ g, (cmd g).length=3 := by decide +kernel

theorem safeCommands : ∀ g, (cmd g).all safe=true := by decide +kernel

theorem outputs : ∀ g b, DrumMirror.Rail.check 12 (dest g b) (cmd g) (bounds g b)
    12 (source g b)=true := by decide +kernel

theorem table : ∀ g b, (source g b).testBit 3=pin g b ∧
    (launch g b).testBit 14=lamp g b ∧
    (∀ i : Fin 8,(source g b).testBit (4+i.val)=(Five.packet (phase g b)).testBit i.val) ∧
    (∀ i : Fin 8,(dest g b).testBit (4+i.val)=
      (Five.packet (goal g b)).testBit i.val) := by decide +kernel

theorem unique : ∀ s v : Fin 5,
    (∀ i : Fin 8,(Five.packet s).testBit i.val=(Five.packet v).testBit i.val) → s=v :=
  by decide +kernel

end Rule30.DrumPitch
"""
if __name__=='__main__':print(module())

