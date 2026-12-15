import Rule30.CompassBellCrestTempoFieldCarryChimeReset

/-! This accounts also for the one pair straddling the switch.
The straddling report depends on the changed operand and original
selector. Every later test uses the new selector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Recur.Tag (reports)

def observed (w : Word) (k : Nat) (e f : Bool) (t : Nat) :=
  ∃u,Recur.signal (Recur.trace (seed w) k e f) u ∧ t=u+period+31290

def verdict (a b e f : Bool) (i k : Nat) :=
  if i<k then a&&b else if i=k then a&&Recur.flip b e f else Recur.flip a e f&&b

theorem crossing (w : Word) (k i : Nat) (e f : Bool) :
    let z := amended (emits (menu w) false) k e f
    (z i=true ∧ z (i+1)=true) ↔
      verdict (current w (i+1)) (menu w (i+1)) e f (i+1) k=true := by
  dsimp only [amended,emits]
  change ((if i<k then current w (i+1) else Recur.flip (current w (i+1)) e f)=true ∧
    (if i+1<k then Recur.result (current w (i+1)) (menu w (i+1))
      else Recur.flip (Recur.result (current w (i+1)) (menu w (i+1))) e f)=true) ↔ _
  unfold verdict
  rcases Nat.lt_trichotomy (i+1) k with l|l|l
  · rw [if_pos (by omega),if_pos l,if_pos l,Recur.joint]
  · rw [if_pos (by omega),if_neg (by omega),if_neg (by omega),if_pos l]
    cases current w (i+1) <;> cases menu w (i+1) <;> cases e <;> cases f <;> decide
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    ←flipResult,Recur.joint]

theorem diagnostic (w : Word) (k t : Nat) (e f : Bool) :
    observed w k e f t ↔ ∃i,t=finish (i+1) ∧
      verdict (current w (i+1)) (menu w (i+1)) e f (i+1) k=true := by
  simp only [observed,seed,(edited _ _ _ _).pair,crossing]
  constructor
  · rintro ⟨u,⟨i,rfl,q⟩,rfl⟩
    exact ⟨i,by unfold finish Recur.anchor period;omega,q⟩
  rintro ⟨i,rfl,q⟩
  exact ⟨_,⟨i,rfl,q⟩,by unfold finish Recur.anchor period;omega⟩

theorem ahead (w : Word) (k t : Nat) (e f : Bool) (h : t<finish k) :
    observed w k e f t ↔ reports (seed w) t := by
  rw [diagnostic,show seed w=switched w false by rfl,asPair]
  apply exists_congr
  intro i
  apply and_congr_right
  intro l
  rw [verdict,if_pos (by unfold finish period at *;omega),Bool.xor_false,Bool.and_eq_true]

theorem rightNow (w : Word) (k : Nat) (e f : Bool) :
    observed w k e f (finish k) ↔ current w k=true ∧ Recur.flip (menu w k) e f=true := by
  rw [diagnostic]
  constructor
  · rintro ⟨i,h,g⟩
    rw [show i+1=k by unfold finish period at h;omega,verdict,
      if_neg (by omega),if_pos rfl,Bool.and_eq_true] at g
    exact g
  intro h
  cases k with
  | zero => exact absurd h.1 (by exact Bool.false_ne_true)
  | succ k =>
    exact ⟨k,rfl,by rw [verdict,if_neg (by omega),if_pos rfl,Bool.and_eq_true];exact h⟩

theorem afterEdit (w : Word) (k t : Nat) (e f : Bool) (h : finish k<t) :
    observed w k e f t ↔ reports (switched w (e^^f)) t := by
  rw [diagnostic,asPair]
  apply exists_congr
  intro i
  apply and_congr_right
  intro l
  have r : k<i+1 := by unfold finish period at *;omega
  rw [verdict,if_neg (by omega),if_neg (by omega),Bool.and_eq_true,
    Recur.flip,Bool.xor_assoc]

theorem editedTail (w : Word) (k t : Nat) (e f : Bool) (h : finish k<t)
    (p : finish 1≤t) (l : finish w.length≤t) :
    observed w k e f t ↔ Recur.flip (root w) e f=true ∧ ∃n,t=finish w.length+447663*n := by
  rw [afterEdit _ _ _ _ _ h,branchReports _ _ _ p l,Recur.flip,Bool.xor_assoc]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
