import Rule30.TwoRenewComparePatch
import Rule30.TwoRenewCompareResidue

/-!
A compressed source installation. Its time and support bounds
depend only on the second reload b, independent of the two starting
values and the first reload a. The two operands are kept separate
until each physical comparison.
-/
namespace Rule30.Two.Renewal.Compare
open Feedback.Five.Latch.Once (pulse)

def search (a b x y : Nat) := batch (width b) (xs a b x) (ys b y) (b+1)
def compact (a b x y : Nat) := moving (width b) (xs a b x) (ys b y) (b+1)
def station (a b x y : Nat) := fixed (width b) (xs a b x) (ys b y) (b+1)
def turns (b : Nat) := (10*width b+2)*(b+1)

theorem accepted (a b x y : Nat) :
    (search a b x y).action 4=0 ↔
      Halts (step Source.table) (stopped Source.table) (Source.start a b x y) := by
  rw [search,result,show ∀ b, Feedback.Five.Latch.level b true=0 ↔ b=true by decide,
    passed_iff,covered]
  rfl

theorem length (a b x y : Nat) : (search a b x y).cost=turns b :=
  batch_cost _ _ _ _

theorem budget (a b x y : Nat) :
    ((compact a b x y).data []).length≤13365+211*turns b :=
  (support (width b) (xs a b x) (ys b y) (b+1)).2

theorem stationary (a b x y t : Nat) :
    Feedback.Five.detector.fires (run ((station a b x y).row []) t) ↔
      t=13*(2049*(turns b+106))+4 ∧
      Halts (step Source.table) (stopped Source.table) (Source.start a b x y) := by
  rw [station,fixed_site,covered]
  rfl

theorem divides (a b x y t : Nat) :
    Feedback.Five.detector.fires (run ((station a b x y).row []) t) ↔
      t=13*(2049*(turns b+106))+4 ∧ Nat.gcd (a+1) (b+1) ∣ gap x y := by
  rw [stationary,arithmetic]

theorem inputs (a b x y i j : Nat) (l : i<b+1) (p : j<width b) :
    let r := (compact a b x y).row []
    let d : Int := -6*↑(stride (width b)*i)-60*j
    run r (time (width b) i+(130*j+26)) (d-13)=(visit a x i%(b+1)).testBit j ∧
    run r (time (width b) i+(130*j+78)) (d-37)=(y%(b+1)).testBit j :=
  visible (ready (batch (width b) (xs a b x) (ys b y) (b+1))) l p

theorem first (a b x y i : Nat) (hy : y≤b) :
    Earliest (width b) (xs a b x) (ys b y) i ↔
      First (due a x) (due b y) (visit a x i) := by
  constructor
  · rintro ⟨e,p⟩
    refine ⟨(match_iff a b x y i hy).mp e,?_⟩
    intro t l h
    obtain ⟨j,rfl⟩ := listed h.1
    exact p j ((ordered a x j i).mp l) ((match_iff a b x y j hy).mpr h)
  rintro ⟨e,p⟩
  refine ⟨(match_iff a b x y i hy).mpr e,?_⟩
  intro j l h
  exact p _ ((ordered a x j i).mpr l) ((match_iff a b x y j hy).mp h)

theorem small (a b x y i : Nat) (h : Earliest (width b) (xs a b x) (ys b y) i) :
    i<b+1 := by
  have e : Match a b x y (i%(b+1)) := (periodic a b x y i).mpr h.1
  have q : i%(b+1)<b+1 := Nat.mod_lt _ (by omega)
  exact Nat.lt_of_not_ge fun l => h.2 _ (by omega) e

theorem direct (a b x y t : Nat) (hy : y≤b) :
    pulse ((compact a b x y).row []) t ↔
      ∃ i, t=event (width b) i ∧ First (due a x) (due b y) (visit a x i) := by
  rw [compact,report]
  exact ⟨fun ⟨i,_,e,h⟩ => ⟨i,e,(first _ _ _ _ _ hy).mp h⟩,fun ⟨i,e,h⟩ =>
    let p := (first _ _ _ _ _ hy).mpr h
    ⟨i,small _ _ _ _ _ p,e,p⟩⟩

theorem reduce_y (a b x y : Nat) : compact a b x y=compact a b x (y%(b+1)) := by
  have h : ys b y=ys b (y%(b+1)) := by funext;unfold ys;rw [Nat.mod_mod]
  rw [compact,compact,h]

theorem reduced (a b x y t : Nat) :
    pulse ((compact a b x y).row []) t ↔
      ∃ i, t=event (width b) i ∧ First (due a x) (due b (y%(b+1))) (visit a x i) := by
  rw [reduce_y]
  exact direct _ _ _ _ _ (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))

end Rule30.Two.Renewal.Compare
