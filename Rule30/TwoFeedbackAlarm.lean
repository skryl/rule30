import Rule30.TwoFeedbackWall

/-!
An exact literal spatial detector at a fixed place. From a terminal
packet on the striped background the only possible hit is at the
zero-test tick, and it occurs precisely on zero. The high column
at site 5 after tick 27 excludes all later copies forever.
-/
namespace Rule30.Two.Feedback.Wall
open Recurrent Recurrent.Line Packet Plan.Packed Routing.Op Plan.Pinned

def pattern : Nat := 0x1c94c45ffcb049e330aaaaaaaaaaaaaaaaa

def detector : Detector :=
  ⟨-64,List.ofFn (fun i : Fin 137 => pattern.testBit i.val),by
    intro h
    have p := congrArg List.length h
    simp only [List.length_ofFn,List.length_nil] at p
    omega⟩

theorem fires (r : Row) : detector.fires r ↔ Has r (-64) 137 pattern := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,Has]
  exact ⟨fun h i l => (h ⟨i,l⟩).symm,fun h i => (h _ i.isLt).symm⟩

private theorem striped (i : Nat) (u : i<64) : pattern.testBit i=stripe (-64+i) := by
  have p : ∀ j : Fin 64, pattern.testBit j.val=stripe (-64+j.val) := by decide +kernel
  exact p ⟨i,u⟩

theorem seen {r : Row} (f : detector.fires r) : Seen r 0 := by
  intro i l u
  have e := ((fires r).mp f (64+i).toNat (by omega)).symm.trans (striped _ (by omega))
  rwa [show -64+↑(64+i).toNat=i by omega] at e

def place (r : Row) (k : Nat) : Row := fun i => r (i-6*k)

theorem aligned {r y : Row} {k t : Nat} (a : LeftEq r (Line.clock k y)) (b : t<13*k) :
    ¬detector.fires (run (place r k) t) := by
  intro f
  apply quiet a b
  intro i lo hi
  have g := seen f (i+6*k) (by omega) (by omega)
  unfold place at g
  rw [translate,show i+6*k-6*k=i by omega] at g
  rw [g]
  unfold stripe
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)

private def initial (b : Bool) := join 1 68 0xaaaaaaaaaaaaaaaaa (word (packet b))

private theorem timing (b : Bool) (t : Fin 27) :
    agree 8 (evolve (initial b) t.val >>> (68-t.val)) (pattern >>> 64)=true → t.val=4 := by
  decide +revert +kernel

private theorem terminal (b : Bool) :
    agree 137 (evolve (initial b) 4) pattern=true ↔ b=false := by decide +revert +kernel

variable {r : Row} {b : Bool}

private theorem full (a : At r stripe (packet b)) : Has r (-68) 170 (initial b) := by
  have h : Has r (-68) 68 0xaaaaaaaaaaaaaaaaa := by
    have e : ∀ i : Fin 68, Nat.testBit 0xaaaaaaaaaaaaaaaaa i.val=stripe (-68+i.val) := by
      decide +kernel
    intro i hi
    rw [a.base _ (by omega)]
    exact e ⟨i,hi⟩
  exact h.append a.data

private theorem held (a : At r stripe (packet b)) : Held (run r 27) 5 := by
  apply spread (i:=-1) (n:=3)
  apply pin_of_alternating
  refine ⟨(a.base (-1) (by decide)).trans rfl,?_⟩
  intro j hj
  rw [a.base _ (by omega),a.base _ (by omega)]
  have e := adjacent (j-1)
  rw [Int.sub_add_cancel] at e
  cases l : stripe (j-1) <;> cases m : stripe j <;> simp_all

theorem exact_time (a : At r stripe (packet b)) (t : Nat) :
    detector.fires (run r t) ↔ t=4 ∧ b=false := by
  rw [fires]
  constructor
  · intro f
    have small : t<27 := by
      apply Nat.lt_of_not_ge
      intro l
      have v := held a (t-27)
      rw [← run_add,show 27+(t-27)=t by omega] at v
      exact Bool.noConfusion ((f 69 (by decide)).trans v)
    have g := (full a).after (m:=68-t+8) t (by omega)
    have e : t=4 := by
      apply timing b ⟨t,small⟩
      change agree 8 (evolve (initial b) t >>> (68-t)) (pattern >>> 64)=true
      apply agrees
      intro i hi
      rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,g _ (by omega),f _ (by omega)]
      congr 1
      omega
    subst t
    refine ⟨rfl,(terminal b).mp (agrees ?_)⟩
    intro i hi
    exact (((full a).after (m:=137) 4 (by decide)) i hi).trans (f i hi).symm
  · rintro ⟨rfl,h⟩
    exact ((full a).after (m:=137) 4 (by decide)).replace (by decide) ((terminal b).mpr h)

end Rule30.Two.Feedback.Wall
