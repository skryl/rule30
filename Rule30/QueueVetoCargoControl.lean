import Rule30.QueueVetoCargoData

/-! A single-site edit is a counterfactual, never part of
the simulation. Test the edited row with exactly the original
clock. No extension with the original terminal can pass. -/
namespace Rule30.QueueVeto.Cargo
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)

variable (w : Word) (b : Bool)

def pre := pack w++[false,false,false]
def tile := (sender w b).row (time w b (count w.length))
def edited : Row := fun i => toggle w.length (contact w b)
  (i+↑(date w.length)-site w.length)

theorem detached : edited w b=tile w (!b) := by
  funext i
  rw [edited,exchange,contact,start,Copper.translate,tile,readout,frame]
  congr 1
  omega

theorem exactRead :
    parse (sender w b) 6 (tile w b) (count w.length) (pre w++(b::[]))=true := by
  rw [pre,List.append_assoc]
  exact (generatedRead w b).2.1

theorem slot :
    (sender w b).tap (count w.length+(pre w).length+1)=pin w.length := by
  have a : count w.length+(pre w).length+1=rank w.length := by
    rw [pre,List.length_append,packed,show [false,false,false].length=3 from rfl]
    unfold rank size
    omega
  rw [a,tap _ _ _ (Nat.le_refl _)]
  rfl

theorem lastRead : tile w b (pin w.length)=b := by
  have h := terminal w b
  rw [tap _ _ _ (Nat.le_refl _)] at h
  exact h

theorem unbiased : Wire.binaryBias (sender w b) (count w.length) (pre w)=false := by
  have h := Wire.binary (exactRead w b)
  rw [slot,lastRead] at h
  exact (show ∀ x y : Bool, y=(x ^^ y) → x=false by decide) _ _ h

theorem matched (x : Row) (a : Bool) (u : Word)
    (h : parse (sender w b) 6 x (count w.length) (pre w++(a::u))=true) :
    x (pin w.length)=a := by
  have q := Wire.binary h
  rwa [slot,unbiased,Bool.false_xor] at q

theorem vetoRead (u : Word) :
    parse (sender w b) 6 (edited w b) (count w.length) (pre w++(b::u))=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have q := matched w b _ _ _ h
  rw [detached,lastRead] at q
  exact (show ∀ z : Bool, (!z)≠z by decide) _ q

theorem vetoTerminal :
    parse (sender w b) 6 (edited w b) (count w.length) (payload w b)=false := by
  have h := vetoRead w b []
  rw [pre,List.append_assoc] at h
  exact h

end Rule30.QueueVeto.Cargo
