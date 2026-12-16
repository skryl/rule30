import Rule30.TagRelayApexVertical

/-! Record all early samples, then use a width bound at each preceding tick to prove that these samples are independent of the arbitrary eastern exterior. -/
namespace Rule30.TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Plan.Packed (join update ones)
open Rule30.Packet (Has evolve loss)
open Ruler (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock bit)
open Sixteen.Ending (check)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 240000000

def beat (i : Nibble) (t : Nat) :=
  if i=5 ∧ t=1453 then true else stock (90+t) (-239-↑t)

def record (i : Nibble) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,t,v => decide (v.testBit (2825-t)=beat i t) && record i k (t+1) (evolve v 1)

theorem heard {i : Nibble} {k t v s : Nat} (h : record i k t v=true) (l : s<k) :
    (evolve v s).testBit (2825-(t+s))=beat i (t+s) := by
  induction k generalizing t v s with
  | zero => omega
  | succ k ih =>
    rw [record,Bool.and_eq_true,decide_eq_true_eq] at h
    cases s with
    | zero => simpa [evolve] using h.1
    | succ s =>
      rw [show t+s.succ=t+1+s by omega]
      exact ih h.2 (by omega)

private theorem listened (i : Nibble) :
    record i (tick i) 0 (packed i)=true := by decide +revert +kernel

theorem measured (i : Nibble) {t : Nat} (l : t<tick i) :
    (evolve (packed i) t).testBit (2825-t)=beat i t := by
  simpa using heard (listened i) l


end Rule30.TagRelay.Apex
