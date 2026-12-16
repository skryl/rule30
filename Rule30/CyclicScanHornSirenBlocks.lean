import Rule30.CyclicScanHornSirenSource

/-! The entire queue on every four-pop boundary. The pending generated one crosses every original zero. After a finite transient the flagged branch contains only a growing train of real Siren packets. -/
namespace Rule30.CyclicScan.HornSiren
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Siren
open Pulse (Word)
set_option Elab.async false

def returns (b : Bool) := pending b ++ [lo,hi]

theorem startAt (p : Nat) (b : Bool) :
    orbit p b 0=packet original 0 (some b::hi::older (4*p)) := by
  rw [orbit,source,after,iterateSource]
  simp [input,plain,older,hi,lo]

theorem firstAt (p : Nat) (b : Bool) :
    orbit p b 4=packet original 1 (hi::(older (4*p)++pending b)) := by
  have r : write original 0 (some b)=pending b := by cases b <;> rfl
  change after (orbit p b 0) 4=_
  rw [startAt,cycle,r]
  rfl

theorem waiting (p : Nat) (b : Bool) (d : Nat) (l : d≤4*p) :
    orbit p b (4*(2+d))=packet original (2+d) (older (4*p-d)++returns b) := by
  induction d with
  | zero =>
    change after (orbit p b 4) 4=_
    rw [firstAt,cycle,otherSlot _ (by decide),List.append_assoc]
    rfl
  | succ d ih =>
    rw [show 4*(2+d.succ)=4*(2+d)+4 by omega,orbit,add,←orbit,ih (by omega),
      show 4*p-d=4*p-d.succ+1 by omega,older,List.replicate_succ,List.cons_append,
      cycle,idle,List.append_nil]
    rw [show 2+d+1=2+d.succ by omega]
    rfl

theorem arrival (p : Nat) (b : Bool) :
    orbit p b (4*date p)=packet original (date p) (returns b) := by
  have e := waiting p b (4*p) (by omega)
  rwa [show 2+4*p=date p by unfold date;omega,Nat.sub_self] at e

theorem later (p : Nat) (b : Bool) (k : Nat) :
    orbit p b (4*(date p+k))=packet original (date p+k) (rest b k) := by
  induction k with
  | zero => rw [Nat.add_zero,arrival];cases b <;> rfl
  | succ k ih =>
    obtain ⟨a,u,e,h⟩ := restStep p b k
    rw [show 4*(date p+k.succ)=4*(date p+k)+4 by omega,orbit,add,←orbit,ih,e,cycle,h]
    rfl

theorem trainAt (p k : Nat) :
    orbit p true (4*(date p+(k+5)))=
      packet original (date p+(k+5)) (train (k+3)) := later p true (k+5)

theorem doubled (p k : Nat) :
    orbit p true (4*(date p+(k+5))+4*(k+3))=
      packet original (date p+(k+5)+(k+3)) (train (2*(k+3))) := by
  rw [orbit,add,←orbit,trainAt]
  simpa using expand original (k+3) [] (date p+(k+5))

end Rule30.CyclicScan.HornSiren
