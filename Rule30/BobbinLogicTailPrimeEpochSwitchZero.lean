import Rule30.BobbinLogicTailPrimeEpochSwitchWest

/-!
A finite passive alarm for the full high operand. It checks for a
fixed list of words in a window moving one site west per tick. A
match is equivalent to a sample with high value zero, at every
physical time and for every legal input. All such samples lie in
the first pass of the instruction table.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.West
open Grid.Revisit.Visit.Three.SyncWest
open Ruler.Tapped.Flow (Digital)

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {m n x y : Nat} {f : Split.Signals}
variable {d i : Nat} {R : Nat → Nat} {p : Chain.Signs}

def legal (f : Split.Signals) (m x y : Nat) :=
  x<2^m ∧ (Split.bias f m x).toNat≤y

theorem positive_input (f : Split.Signals) (hx : x<2^m) (hy : 0<y) :
    legal f m x y := by
  refine ⟨hx,?_⟩
  cases Split.bias f m x <;> simp <;> omega

theorem execute (a : Digital f) (l : legal f m x y) (t : Nat) :
    Split.run f m (x,y) t=Split.view f m (Split.setting f m x y+t) := by
  induction t with
  | zero => exact (Split.load f l.1 l.2).symm
  | succ t ih => rw [Split.run,ih,Split.step_view a,Nat.add_assoc]

theorem early (h : Split.amount f m n=0) : n<2^m := by
  unfold Split.amount at h
  have q : n/2^m=0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_add_right _ _)
  have e := Nat.mod_add_div n (2^m)
  rw [q,Nat.mul_zero,Nat.add_zero] at e
  exact e ▸ Nat.mod_lt n (Nat.two_pow_pos m)

/-- The reference patterns and tested positions are fixed by rank
    and width. The alarm receives only the current moving window. -/
def alarm (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (m : Nat) (window : Row) :=
  (List.range (2^m)).any fun j =>
    (Split.amount (physical seed R i p) m j == 0) &&
      signal source (date R i p j) window

theorem alarm_spec (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (m n t : Nat) :
    alarm R i p m (camera (patch R i p n) t)=true ↔
      ∃k,t=interval i*k ∧ Split.amount (physical seed R i p) m (n+k)=0 := by
  simp only [alarm,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨j,_,z,h⟩
    obtain ⟨k,b,rfl⟩ := (later R i p n j t).mp
      ((exact_age fresh (date R i p j) (date R i p n) t).mp h)
    exact ⟨k,b,z⟩
  rintro ⟨k,b,z⟩
  exact ⟨n+k,early z,z,(exact_age fresh _ _ _).mpr ((later R i p n (n+k) t).mpr
    ⟨k,b,rfl⟩)⟩

theorem exact_zero (h : Tower seed d R) (i : Nat) (p : Chain.Signs)
    (l : legal (physical seed R i p) m x y) (t : Nat) :
    let f := physical seed R i p
    let w := patch R i p (Split.setting f m x y)
    alarm R i p m (camera w t)=true ↔
      ∃k,t=interval i*k ∧ (Split.run f m (x,y) k).2=0 := by
  dsimp only
  simp only [alarm_spec,execute (physical_digits h i p) l,Split.view]

theorem deadline (h : Tower seed d R) (i : Nat) (p : Chain.Signs)
    (l : legal (physical seed R i p) m x y) (k : Nat)
    (z : (Split.run (physical seed R i p) m (x,y) k).2=0) :
    Split.setting (physical seed R i p) m x y+k<2^m := by
  rw [execute (physical_digits h i p) l] at z
  exact early z

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.West
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
