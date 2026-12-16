import Rule30.TagRelayApexBridgeFaultRun

/-! At every ordinary tick the physical trajectory obeys Rule 30 except for the indicated clears. The four packet cells are tested before and after the first one. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open Sixteen.Switch (Table)
namespace Bridge.Fault.Dual
open Repeater (Mask)
set_option maxHeartbeats 1200000
variable {x v y : Row} {n t : Nat} {i : Nibble} {F : Nat → Table}

open Beacon.Long (program)
open Repeater.Clear (erase)
open Rule30.Packet (Has)

/-- Action on the row just produced by the local rule. -/
def clear (a b : Bool) (s : Nat) (z : Row) :=
  if b=true ∧ s=541271 then erase z 175
  else if a=true ∧ s=2066 then erase z (-876)
  else z

private theorem earlier (x : Row) (a : Bool) (t : Nat) :
    attempt x a (t+1)=
      if a=true ∧ t+1=2066 then erase (Rule30.step (attempt x a t)) (-876)
      else Rule30.step (attempt x a t) := by
  cases a
  · simp [attempt,run]
  simp only [attempt,if_true,true_and,Loss.trial]
  by_cases c : t+1<2066
  · rw [if_pos c,if_pos (by omega : t<2066),if_neg (by omega),run]
  rw [if_neg c]
  by_cases d : t+1=2066
  · rw [if_pos d,if_pos (by omega : t<2066),show t=2065 by omega]
    rfl
  rw [if_neg d,if_neg (by omega : ¬t<2066),
    show t+1-2066=t-2066+1 by omega,run]

theorem segmentStep (x : Row) (a b : Bool) (t : Nat) :
    segment x a b (t+1)=clear a b (t+1) (Rule30.step (segment x a b t)) := by
  rw [segment,segment,clear]
  by_cases h : b=true ∧ 541271≤t
  · rw [if_pos h,if_pos (show b=true ∧ 541271≤t+1 from ⟨h.1,by omega⟩),
      if_neg (by omega : ¬(b=true ∧ t+1=541271)),if_neg (by omega),
      show t+1-541271=t-541271+1 by omega,run]
  rw [if_neg h]
  by_cases e : b=true ∧ t+1=541271
  · rw [if_pos e,if_pos (show b=true ∧ 541271≤t+1 from ⟨e.1,by omega⟩),
      show t+1-541271=0 by omega,run,interrupt,←e.2,earlier,if_neg (by omega)]
  rw [if_neg e,if_neg (show ¬(b=true ∧ 541271≤t+1) by
    rintro ⟨q,p⟩
    have w : ¬541271≤t := fun u => h ⟨q,u⟩
    exact e ⟨q,by omega⟩),earlier]

theorem transition (x : Row) (a b : Mask) (n : Nat) (l : t<L) :
    trial x a b (L*n+t+1)=
      clear (a n) (b n) (t+1) (Rule30.step (trial x a b (L*n+t))) := by
  rw [Nat.add_assoc,interval _ _ _ _ (by omega),atTick _ _ _ _ l,segmentStep]

def generated (x : Row) (a b : Mask) (n : Nat) :=
  Rule30.step (trial x a b (L*n+2065))

theorem produced (x : Row) (a b : Mask) (n : Nat) :
    generated x a b n=run (board x a b n) 2066 := by
  rw [generated,atTick _ _ _ _ (by decide),segment,if_neg (by omega),
    attempt,Loss.trial,if_pos (by decide : 2065<2066),ite_self]
  rfl

theorem emission (g : Ready x (Stream.tape (program F) 0) i) (a b : Mask) (n : Nat) :
    Has (generated x a b n) (-877) 4 (if label F b i n=5 then 6 else 0) := by
  rw [produced]
  have c := active g a b n
  change Ready _ (drive (script (F n)) _) _ at c
  rw [drive,Cross.issue] at c
  exact Loss.packet c (by unfold gap;omega)

theorem edited (x : Row) (a b : Mask) (n : Nat) (j : Int) :
    trial x a b (L*n+2066) j=
      if a n=true ∧ j= -876 then false else generated x a b n j := by
  rw [show L*n+2066=L*n+2065+1 by omega,transition _ _ _ _ (by decide)]
  cases h : a n <;> simp [clear,h,erase,generated]

theorem single (g : Ready x (Stream.tape (program F) 0) i) (a b : Mask) (n : Nat) (j : Int) :
    trial x a b (L*n+2066) j≠generated x a b n j ↔
      j= -876 ∧ a n=true ∧ label F b i n=5 := by
  rw [edited]
  by_cases e : j= -876
  · subst j
    have u := (emission g a b n 1 (by decide)).symm
    rw [show (-877:Int)+↑(1:Nat)= -876 by decide] at u
    cases h : a n <;> by_cases p : label F b i n=5 <;> simp [u,p] <;> decide
  simp [e]

theorem packet (g : Ready x (Stream.tape (program F) 0) i) (a b : Mask) (n : Nat) :
    Has (trial x a b (L*n+2066)) (-877) 4
      (if label F b i n=5 then (if a n then 4 else 6) else 0) := by
  intro j l
  rw [edited,(emission g a b n _ l).symm]
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
    cases h : a n <;> by_cases p : label F b i n=5 <;> simp [p] <;> decide

end Bridge.Fault.Dual


end Rule30.TagRelay.Apex
