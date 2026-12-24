import Rule30.QueueDialWakeWest

/-! A pulse is tagged at the unique western side where the local
comparison first clears the incoming flag. The position is proved
from the dyadic valuation of the common logical age. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
open Pulse (Word)
open Ruler (frame)
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

def rank (i : Nat) := Bearing.level p w+1+i
def depth (i : Nat) := Chase.depth p w (rank p w i)
def power (i : Nat) := 2^rank p w i

theorem base : Wake.seedTime p w=power p w 0 := by
  rw [Wake.seedTime,Gauge.scale,power,rank,Nat.add_zero,Nat.pow_succ']

theorem ordered {i j : Nat} (h : i<j) :
    depth p w i<depth p w j := Chase.increasing _ _ (by unfold rank;omega) (by unfold rank;omega)

theorem earlier {i j : Nat} (h : i≤j) : power p w i≤power p w j :=
  Nat.pow_le_pow_right (by decide) (by unfold rank;omega)

theorem positive (i : Nat) : 0<power p w i := Nat.two_pow_pos _

theorem atRank (i : Nat) :
    -1-↑(depth p w i)=(meter p w).tap (rank p w i) := by
  have h := Gauge.negative p w (rank p w i) (by unfold rank;omega)
  unfold depth Chase.depth Skate.distance;omega

def signal (s m : Nat) :=
  Wake.carry p w s m && Wake.localBit p w s m

theorem hit (s m : Nat) (l : Wake.size p w≤s) :
    signal p w s m=true ↔ Rightmost ((meter p w).row s) (meter p w).x (-1-↑m) := by
  let q := meter p w
  rw [signal,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩
    have h := (Wake.correct p w s m l).mp a
    refine ⟨?_,fun i g => h i (by omega)⟩
    intro e
    have f : Wake.carry p w s (m+1)=true := by
      apply (Wake.correct p w _ _ l).mpr
      intro j g
      by_cases k : j= -1-↑m
      · subst j;exact e
      exact h j (by omega)
    rw [Wake.stage,b] at f
    simp at f
  intro g
  have a : Wake.carry p w s m=true :=
    (Wake.correct p w _ _ l).mpr (fun i u => g.2 i (by omega))
  refine ⟨a,?_⟩
  cases h : Wake.localBit p w s m
  · have f : Wake.carry p w s (m+1)=true := by rw [Wake.stage,a,h];rfl
    exact False.elim (g.1 ((Wake.correct p w _ _ l).mp f _ (by omega)))
  rfl

theorem only {x y : Row} {a b : Int} (h : Rightmost x y a) (g : Rightmost x y b) : a=b := by
  rcases Int.lt_trichotomy a b with l|l|l
  · exact False.elim (g.1 (h.2 _ l))
  · exact l
  exact False.elim (h.1 (g.2 _ l))

theorem detected (s m j d : Nat) (l : Wake.size p w≤s) (h : s=2^j*(2*d+1)) :
    signal p w s m=true ↔ -1-↑m=(meter p w).tap j := by
  let q := meter p w
  have a := Cursor.detect q j d 0
  rw [Nat.zero_add,q.zero,←h] at a
  rw [hit p w s m l]
  exact ⟨fun g => only g a,fun e => e.symm ▸ a⟩

theorem ready (i s : Nat) (l : power p w i≤s) : Wake.seedTime p w≤s := by
  rw [base]
  exact Nat.le_trans (earlier p w (Nat.zero_le i)) l

theorem pulse (s m i d : Nat) (h : s=power p w i*(2*d+1)) :
    signal p w s m=true ↔ m=depth p w i := by
  have u : power p w i≤s := h ▸ Nat.le_mul_of_pos_right _ (by omega)
  rw [detected p w s m (rank p w i) d (Nat.le_trans (Wake.fits p w) (ready p w i s u)) h,
    ←atRank]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
