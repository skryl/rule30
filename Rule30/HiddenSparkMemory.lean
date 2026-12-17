import Rule30.HiddenSparkStation

/-!
Activation creates an unbounded sequence of repeatedly changing
digits. A moving seam leaves a different bit arbitrarily far into
the tape. This excludes a return of the whole row at every candidate
delay. The unchanged right tail gives a rightmost changed site.
-/
namespace Rule30.HiddenSpark
open HiddenTile HiddenTile.Relay
open Ruler (frame)

set_option maxHeartbeats 2000000 in
theorem marker : ∀ i : Fin seam.count, 5<seam.width i.val ∧
    (seam.value i.val).testBit 5=false := by decide +kernel

theorem arriving (w : Data) (n : Nat) :
    frame (seed w true true) (date n) (-78*(n:Int)+5)=false := by
  obtain ⟨i,l,h⟩ := (travel w n).2
  obtain ⟨r,q⟩ := marker ⟨_,l⟩
  exact (h 5 r).trans q

theorem dormant (w : Data) (n : Nat) (u : 0<n) :
    frame (seed w true true) 119 (-78*(n:Int)+5)=true := by
  have q : ∀ b, (tile b).testBit 5=true := by decide +kernel
  rw [(launch w).1 _ (by omega),Int.sub_zero,braid,lane,
    show ((-78*(n:Int)+5)%26).toNat=5 by omega]
  exact q _

def period (n : Nat) := 68*2^n

theorem apart (w : Data) (n : Nat) :
    frame (seed w true true) (period n) ≠ seed w true true := by
  intro e
  have q := arriving w (2^n)
  rw [date,Nat.add_comm,←period,Ruler.add,e,dormant w _ (Nat.two_pow_pos n)] at q
  contradiction

theorem ground (w : Data) (n : Nat) (i : Int) (l : 139<i) :
    frame (seed w true true) (period n) i=seed w true true i := by
  rw [right _ _ _ _ _ l,untouched _ _ _ _ (by omega),←idle,
    show period n=17*(4*2^n) by rw [←Nat.mul_assoc];rfl,repeats]

structure Digit (x : Row) (p : Nat) (j : Int) : Prop where
  edge : Rightmost (frame x p) x j

variable {x : Row} {i j : Int} {p n : Nat}

theorem digit (w : Data) (n : Nat) :
    ∃ i, i≤139 ∧ Digit (seed w true true) (period n) i := by
  obtain ⟨i,h⟩ := exists_rightmost (apart w n) (ground w n)
  exact ⟨i,by
    apply Classical.byContradiction
    intro e
    exact h.1 (ground w n _ (by omega)),⟨h⟩⟩

theorem Digit.shift (h : Digit x p j) (t : Nat) :
    Rightmost (frame x (t+p)) (frame x t) j := by
  rw [Nat.add_comm,Ruler.add]
  exact Ruler.front h.edge t

theorem Digit.flip (h : Digit x p j) (t : Nat) :
    frame x (t+p) j=(!frame x t j) :=
  (show ∀ a b : Bool, a≠b → a= !b by decide) _ _ (h.shift t).1

theorem Digit.double (h : Digit x p j) (t : Nat) (i : Int) (u : j≤i) :
    frame x (t+(p+p)) i=frame x t i := by
  rw [←Nat.add_assoc]
  rcases show j=i ∨ j<i by omega with e|l
  · rw [←e,h.flip,h.flip];simp
  rw [(h.shift _).2 _ l,(h.shift _).2 _ l]

theorem Digit.next (h : Digit x (period n) j) (g : Digit x (period (n+1)) i) :
    i<j := by
  apply Int.lt_of_not_ge
  intro e
  have q := h.double 0 _ e
  rw [Nat.zero_add,Ruler.origin,show period n+period n=period (n+1) by
    rw [period,period,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]] at q
  exact g.edge.1 q

theorem Digit.position (w : Data) (h : Digit (seed w true true) (period n) i) :
    i≤139-↑n := by
  induction n generalizing i with
  | zero =>
    obtain ⟨j,l,e⟩ := digit w 0
    have := h.edge.unique e.edge
    omega
  | succ n ih =>
    obtain ⟨j,_,e⟩ := digit w n
    have := e.next h
    have := ih e
    omega

end Rule30.HiddenSpark
