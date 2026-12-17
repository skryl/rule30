import Rule30.GridDelayFiveExtension

/-!
Three adjacent highs start an epoch. Scanning west from the next
cell, the first high marks the active carry. This description is
independent of the clock and of the table of tap addresses.
The width of the blank gap is unbounded.
-/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)

def clean (x : Row) (i : Int) := ∀ r,i<r → r< -1 → x r=false
def armed (x : Row) (i : Int) := mark x ∧ clean x i
def active (x : Row) (i : Int) := armed x i ∧ i< -1 ∧ x i=true
def epoch (j m : Nat) := frame seed (8*2^j*m)

theorem live (j m : Nat) : armed (epoch j m) (tap j) := by
  refine ⟨(marker _).mpr ?_,?_⟩
  · rw [Nat.mul_assoc];omega
  intro r a b
  have p := rays.right j 0 m a
  rw [Nat.zero_add,Ruler.origin] at p
  exact p.trans (edge.2 _ b)

theorem source (j m : Nat) : epoch j m (tap j)=decide (m%2=1) := by
  induction m with
  | zero =>
    rw [epoch,Nat.mul_zero,Ruler.origin,edge.2 _ (by have := (depth j).2;omega)]
    decide
  | succ m h =>
    unfold epoch at *
    rw [Nat.mul_succ,rays.flip,h]
    by_cases z : m%2=0
    · rw [decide_eq_false (by omega),decide_eq_true (by omega)];rfl
    rw [decide_eq_true (by omega),decide_eq_false (by omega)];rfl

theorem timing (t j : Nat) : armed (frame seed t) (tap j) ↔ ∃ m,t=8*2^j*m := by
  refine ⟨?_,?_⟩
  · induction j with
    | zero =>
      intro g
      have q := (marker _).mp g.1
      exact ⟨t/8,by rw [Nat.pow_zero,Nat.mul_one];omega⟩
    | succ j ih =>
      intro g
      have a : armed (frame seed t) (tap j) :=
        ⟨g.1,fun r l u => g.2 r (Int.lt_trans (rays.lower _) l) u⟩
      obtain ⟨m,rfl⟩ := ih a
      have q : epoch j m (tap j)=false :=
        g.2 _ (rays.lower _) (by have := (depth j).2;omega)
      rw [source,decide_eq_false_iff_not] at q
      refine ⟨m/2,?_⟩
      rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_assoc (8*2^j) 2,
        show 2*(m/2)=m by omega]
  rintro ⟨m,rfl⟩
  exact live _ _

theorem unique {x : Row} {i j : Int} (a : active x i) (b : active x j) : i=j := by
  rcases Int.lt_trichotomy i j with d|d|d
  · exact False.elim (Bool.false_ne_true ((a.1.2 j d b.2.1).symm.trans b.2.2))
  · exact d
  exact False.elim (Bool.false_ne_true ((b.1.2 i d a.2.1).symm.trans a.2.2))

theorem fires (j m : Nat) : active (epoch j (2*m+1)) (tap j) :=
  ⟨live _ _,by have := (depth j).2;omega,(source _ _).trans (decide_eq_true (by omega))⟩

theorem split (m : Nat) (h : 0<m) : ∃ j k,m=2^j*(2*k+1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases z : m%2=1
    · exact ⟨0,m/2,by rw [Nat.pow_zero,Nat.one_mul];omega⟩
    obtain ⟨j,k,a⟩ := ih (m/2) (by omega) (by omega)
    exact ⟨j+1,k,by rw [Nat.pow_succ',Nat.mul_assoc,←a];omega⟩

theorem active_iff (t : Nat) (i : Int) :
    active (frame seed t) i ↔ ∃ j k,i=tap j ∧ t=8*2^j*(2*k+1) := by
  refine ⟨?_,?_⟩
  · intro g
    have p : 0<t := by
      apply Nat.pos_of_ne_zero
      intro z
      rw [show t=0 by omega,Ruler.origin] at g
      exact Bool.false_ne_true ((edge.2 i g.2.1).symm.trans g.2.2)
    have q := (marker _).mp g.1.1
    obtain ⟨j,k,b⟩ := split (t/8) (by omega)
    have a : t=8*2^j*(2*k+1) := by rw [Nat.mul_assoc,←b];omega
    exact ⟨j,k,unique g (by rw [a];exact fires j k),a⟩
  rintro ⟨j,k,rfl,rfl⟩
  exact fires _ _

theorem signal (j m : Nat) :
    let y := epoch j m
    let z := epoch j (m+1)
    let d := y (tap j)
    let b := tap (j+1)
    z (tap j)=(!d) ∧ z b=(y b ^^ d ^^ Ladder.sign seed 8 tap j 0) ∧
      (armed z b ↔ d=true) := by
  have a := Ladder.act rays j 0 m
  simp only [Ladder.phase,Ladder.delay,Nat.zero_add] at a
  refine ⟨?_,a,?_⟩
  · dsimp only [epoch]
    rw [Nat.mul_succ,rays.flip]
  dsimp only
  rw [source]
  constructor
  · intro h
    have g : epoch j (m+1) (tap j)=false :=
      h.2 _ (rays.lower _) (by have := (depth j).2;omega)
    rw [source,decide_eq_false_iff_not] at g
    exact decide_eq_true (by omega)
  intro h
  have f := of_decide_eq_true h
  exact (timing _ _).mpr ⟨(m+1)/2,by
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_assoc (8*2^j) 2,show 2*((m+1)/2)=m+1 by omega]⟩

end Rule30.Grid.DelayWord.Five
