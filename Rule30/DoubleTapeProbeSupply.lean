import Rule30.DoubleTapeProbeSupplyContact

/-! A dyadic sequence of actual transfers. At time p·2^k the first
k taps are blank again and tap k is high. This same row opens
the transfer to tap k+1. The low-input comparison uses an earlier
or later visit on the same unmodified orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
open Ruler
set_option Elab.async false

structure Driver (x : Row) (p : Nat) (r : Nat → Int) : Prop where
  rays : Transit.Front.Rays x p r
  clean : ∀ k, x (r k)=false

def time (p k : Nat) := p*2^k
def visit (x : Row) (p k : Nat) := frame x (time p k)
def prior (x : Row) (p : Nat) (r : Nat → Int) (k : Nat) := visit x p k (r (k+1))

/-- Both comparisons start with the same physical receiving bit. -/
def start (x : Row) (p : Nat) (r : Nat → Int) (k : Nat) (b : Bool) :=
  if b then time p k else if prior x p r k then time p (k+1) else 0

def openRow (x : Row) (p : Nat) (r : Nat → Int) (k : Nat) (b : Bool) :=
  frame x (start x p r k b)

variable {x : Row} {p : Nat} {r : Nat → Int}

theorem time.next (p k : Nat) : time p (k+1)=time p k+time p k := by
  rw [time,time,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem visit.next (x : Row) (p k : Nat) :
    frame (visit x p k) (time p k)=visit x p (k+1) := by
  rw [visit,visit,←Ruler.add,time.next]

theorem Driver.visit (h : Driver x p r) (k : Nat) :
    Supply.visit x p k (r k)=true ∧
    (∀ j>r k, Supply.visit x p k j=x j) ∧
    ∀ i<k, Supply.visit x p k (r i)=false := by
  have q := h.rays k
  refine ⟨?_,q.2,fun i lt => (q.2 _ (h.rays.earlier lt)).trans (h.clean _)⟩
  exact (show ∀ a b : Bool, a≠b → b=false → a=true by decide) _ _ q.1 (h.clean _)

theorem Driver.cycle (h : Driver x p r) (k t : Nat) (j : Int) (gt : r (k+1)<j) :
    frame (Supply.visit x p (k+1)) t j=frame x t j :=
  (Ruler.front (h.rays (k+1)) t).2 _ gt

theorem Driver.high (h : Driver x p r) (k : Nat) :
    openRow x p r k true (r k)=true ∧
    frame (openRow x p r k true) (time p k)=openRow x p r (k+1) true :=
  ⟨(h.visit k).1,visit.next ..⟩

theorem Driver.low (h : Driver x p r) (k : Nat) :
    ∀ j>r (k+1), openRow x p r k false j=x j := by
  intro j gt
  simp only [openRow,start,Bool.false_eq_true,if_false]
  split
  · exact (h.rays _).2 _ gt
  rw [Ruler.origin]

theorem Driver.transfer (h : Driver x p r) (k : Nat) (b : Bool) :
    let z := openRow x p r k b
    z (r k)=b ∧ z (r (k+1))=prior x p r k ∧
    frame z (time p k) (r k)= !b ∧ frame z (time p k) (r (k+1))=b := by
  cases b
  · have s := (h.low k _ (h.rays.lower k)).trans (h.clean _)
    have f := Ruler.same (a:=r k) (fun j hj => h.low k j (by have := h.rays.lower k;omega))
    refine ⟨s,?_,(f _ _ (Int.le_refl _)).trans (h.visit k).1,?_⟩
    · simp only [openRow,start,Bool.false_eq_true,if_false]
      split
      next e => rw [e];exact (h.visit _).1
      next e => rw [Ruler.origin,h.clean]
                exact (show ∀ b : Bool, b≠true → false=b by decide) _ e
    simp only [openRow,start,Bool.false_eq_true,if_false]
    split
    next e =>
      rw [←Ruler.add,Nat.add_comm]
      change frame x (time p k+p*2^(k+1)) (r (k+1))=false
      rw [h.rays.flip]
      change (!prior x p r k)=false
      rw [e];rfl
    next e =>
      rw [Ruler.origin]
      exact (show ∀ b : Bool, b≠true → b=false by decide) _ e
  refine ⟨(h.visit k).1,rfl,?_,?_⟩
  · rw [(h.high k).2];exact (h.visit _).2.2 k (by omega)
  rw [(h.high k).2];exact (h.visit _).1

theorem Driver.input (h : Driver x p r) (k t : Nat) :
    Rightmost (frame (openRow x p r k true) t)
      (frame (openRow x p r k false) t) (r k) := by
  apply Ruler.front
  constructor
  · rw [(h.transfer k true).1,(h.transfer k false).1]
    decide
  intro j gt
  exact ((h.visit k).2.1 _ gt).trans (h.low k _ (by have := h.rays.lower k;omega)).symm

def contact (x : Row) (p : Nat) (r : Nat → Int) (k : Nat) :=
  last (openRow x p r k true) (openRow x p r k false) (r (k+1)) (time p k)

theorem Driver.contact (h : Driver x p r) (k : Nat) :
    Contact (openRow x p r k true) (openRow x p r k false) (r (k+1))
      (time p k) (Supply.contact x p r k) := by
  apply last.correct
  · rw [(h.transfer k true).2.1,(h.transfer k false).2.1]
  rw [(h.transfer k true).2.2.2,(h.transfer k false).2.2.2]
  decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
