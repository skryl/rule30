import Rule30.DoubleTapeGappedClock
import Rule30.DoubleTapeGappedArrival

/-! A geometric countdown arms a three-bit physical register.
Each positive sample restores the same twenty cells. At zero the
raw cells receive a signed update modulo eight. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
open Ruler

def site (n : Nat) : Int := 202+1818*↑(512*n:Nat)

def input (n : Nat) (p a b c : Bool) := clear (reference p a b c) (site n)

def State (x : Row) (n : Nat) (p a b c : Bool) :=
  Endpoint x (512*n) ∧ Fits x 180 20 (code p a b c)

variable {x y : Row} {p a b c : Bool} {n m : Nat}

theorem reference.edge (p a b c : Bool) :
    Rightmost (reference p a b c) (stock 1928) 200 := by
  constructor
  · rw [reference,if_neg (by decide),if_pos rfl]
    decide
  intro j hj
  exact if_pos (by omega)

theorem reference.fit (p a b c : Bool) :
    Fits (reference p a b c) 180 20 (code p a b c) := by
  intro i hi
  rw [reference,if_neg (by omega),if_neg (by omega),
    show ((180:Int)+i-180).toNat=i by omega]

private theorem install {y : Row} (e : Rightmost x y 200)
    (h : ∀ j≤site n+1, y j=stock 1928 j) :
    Endpoint (clear x (site n)) (512*n) := by
  refine ⟨clear y (site n),⟨?_,?_⟩,?_,⟨?_,⟨0,by decide,
      fun i hi => False.elim (Nat.not_lt_zero i hi)⟩⟩,?_⟩
  · rw [clear,clear,if_neg (by unfold site;omega),if_neg (by unfold site;omega)]
    exact e.1
  · intro j hj
    rw [clear,clear,e.2 _ hj]
  · unfold Aligned
    rw [show Form.right.phase=90 by rfl]
    omega
  · intro i hi
    change i<5 at hi
    rw [clear,h _ (by unfold site;omega),stock,bit.same (j:=90+i) (by omega)]
    simp only [show (199:Int)+1818*↑(512*n:Nat)+i=site n ↔ i=3 by unfold site;omega]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> decide
  intro j hj
  rw [clear,if_neg (by unfold site;omega),h _ (by unfold site;omega),
    Bool.false_and,Bool.xor_false]

theorem input.ready (n : Nat) (p a b c : Bool) : State (input n p a b c) n p a b c := by
  refine ⟨install (reference.edge p a b c) (fun _ _ => rfl),?_⟩
  intro i hi
  rw [input,clear,if_neg (by unfold site;omega)]
  exact reference.fit _ _ _ _ _ hi

theorem State.copy (h : State x n p a b c) (e : ∀ j≥180, y j=x j) :
    State y n p a b c := by
  obtain ⟨z,f,l⟩ := h.1
  refine ⟨⟨z,⟨?_,?_⟩,l⟩,?_⟩
  · rw [e _ (by decide)]
    exact f.1
  · intro i hi
    exact (e _ (by omega)).trans (f.2 _ hi)
  intro i hi
  exact (e _ (by omega)).trans (h.2 _ hi)

theorem State.shorten (h : State x n p a b c) (lt : m<n) :
    x (site m)=true ∧ State (clear x (site m)) m p a b c := by
  obtain ⟨y,e,l⟩ := h.1
  have small (j : Int) (hj : j≤site m+1) : y j=stock 1928 j :=
    l.early _ (by unfold site at hj;omega)
  refine ⟨?_,install e small,?_⟩
  · rw [e.2 _ (by unfold site;omega),small _ (by omega),
      stock,bit.same (j:=93) (by unfold site;omega)]
    decide
  intro i hi
  rw [clear,if_neg (by unfold site;omega)]
  exact h.2 _ hi

theorem State.before (h : State x n p a b c) (t : Nat) (le : t≤1034240*n) :
    ∀ j, 180≤j → j<200 → frame x t j=frame (reference p a b c) t j := by
  refine h.1.same (reference.edge p a b c) ?_ t (by omega)
  intro j lo hi
  let i := (j-180).toNat
  rw [show j=(180:Int)+i by unfold i;omega]
  exact (h.2 i (by unfold i;omega)).trans (reference.fit p a b c i (by unfold i;omega)).symm

theorem State.restore (h : State x n p a b c) (le : m≤n) :
    State (frame x (1034240*m)) (n-m) p a b c := by
  have e := h.1.step (m:=512*m) (by omega)
  rw [show 2020*(512*m)=1034240*m by omega,show 512*n-512*m=512*(n-m) by omega] at e
  refine ⟨e,?_⟩
  intro i hi
  rw [h.before _ (by omega) _ (by omega) (by omega)]
  have r := (reference.returns p a b c).repeatAt m 0 (180+i) (by omega)
  rw [Nat.add_zero,Ruler.origin] at r
  exact r.trans (reference.fit _ _ _ _ _ hi)

theorem State.command (h : State x n p a b c) :
    read x=raw a b c ∧ frame x 1 200=decide (n=0) ∧
    read (frame x 11)=(read x+delta p (frame x 1 200))%8 := by
  obtain ⟨u,v,w,z⟩ := h.1.bits
  obtain ⟨f,g⟩ := gate h.2 u v w z
  exact ⟨initial h.2,f.trans (decide_eq_decide.mpr (by omega)),by rw [f];exact g⟩

theorem State.step (h : State x (n+1) p a b c) :
    State (frame x 1034240) n p a b c ∧ frame x 1 200=false ∧
    read (frame x 11)=read x := by
  obtain ⟨u,v,w⟩ := h.command
  refine ⟨h.restore (m:=1) (by omega),v,w.trans ?_⟩
  rw [v,u]
  cases p <;> cases a <;> cases b <;> cases c <;> rfl

theorem countdown (n m : Nat) (le : m≤n) (p a b c : Bool) :
    let y := frame (input n p a b c) (1034240*m)
    State y (n-m) p a b c ∧ read y=raw a b c ∧ frame y 1 200=decide (m=n) ∧
      read (frame y 11)=(read y+delta p (frame y 1 200))%8 := by
  have r := (input.ready n p a b c).restore le
  obtain ⟨u,v,w⟩ := r.command
  exact ⟨r,u,v.trans (decide_eq_decide.mpr (by omega)),w⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
