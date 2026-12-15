import Rule30.DoubleTapeGapped

/-! Two unbounded geometric magnitudes and a signed three-bit update.
One positive transfer consumes a unit on the right and grows the left.
A single clear on either side can shorten its current magnitude. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
open Ruler

def originOf (w : Nat) : Int := 202*(512*w+1)

def machine (w l n : Nat) (p a b c : Bool) : Row := fun j =>
  if j<originOf w+180 then clear (stock 0) (leftCell (512*l)) j
  else input n p a b c (j-originOf w)

structure Device (x : Row) (o : Int) (l n : Nat) (p a b c : Bool) : Prop where
  left : Bank x (512*l)
  right : State (shift x o) n p a b c
  apart : leftCell (512*l)+1<o+180

variable {x : Row} {p a b c : Bool} {w l n m : Nat} {o : Int}

theorem machine.ready (w l n : Nat) (p a b c : Bool) (le : l≤w) :
    Device (machine w l n p a b c) (originOf w) l n p a b c := by
  have apart : leftCell (512*l)+1<originOf w+180 := by unfold leftCell originOf;omega
  refine ⟨(Bank.install (x:=stock 0) (fun _ _ => rfl)).copy ?_,
    (input.ready n p a b c).copy ?_,apart⟩
  · intro j hi
    exact if_pos (by omega)
  intro j hj
  rw [shift,machine,if_neg (by omega),Int.add_sub_cancel]

theorem Device.run (h : Device x o l n p a b c) (le : m≤n) :
    Device (Rule30.run x (1034240*m)) (o+1034240*m) (l+m) (n-m) p a b c := by
  have f := h.left.grow (512*m)
  rw [show 2020*(512*m)=1034240*m by omega,←Nat.mul_add] at f
  have g := h.right.restore le
  have eq : frame (shift x o) (1034240*m)=shift (Rule30.run x (1034240*m)) (o+1034240*m) := by
    funext j
    rw [move,shift,frame,shift,
      show j+o+↑(1034240*m:Nat)=j+(o+1034240*m) by omega]
  rw [eq] at g
  have t := h.apart
  exact ⟨f,g,by unfold leftCell at *;omega⟩

theorem Device.step (h : Device x o l (n+1) p a b c) :
    Device (Rule30.run x 1034240) (o+1034240) (l+1) n p a b c ∧
    frame (shift x o) 1 200=false ∧ read (frame (shift x o) 11)=read (shift x o) :=
  ⟨h.run (m:=1) (by omega),h.right.step.2⟩

theorem Device.sample (h : Device x o l n p a b c) (le : m≤n) :
    let t := 1034240*m
    let y := Rule30.run x t
    let z := shift y (o+t)
    let hit := frame z 1 200
    Device y (o+t) (l+m) (n-m) p a b c ∧
    y 200=decide (l+m≠0) ∧ hit=decide (m=n) ∧
    read z=raw a b c ∧ read (frame z 11)=(raw a b c+delta p hit)%8 := by
  have now := h.run le
  obtain ⟨opening,test,result⟩ := now.right.command
  rw [opening] at result
  exact ⟨now,now.left.test.trans (decide_eq_decide.mpr (by omega)),
    test.trans (decide_eq_decide.mpr (by omega)),opening,result⟩

theorem Device.leftWrite (h : Device x o l n p a b c) (lt : m<l) :
    let j := leftCell (512*m)
    x j=true ∧ Device (clear x j) o m n p a b c := by
  have t := h.apart
  obtain ⟨e,f⟩ := h.left.shorten (d:=512*m) (by omega)
  refine ⟨e,f,h.right.copy ?_,by unfold leftCell at *;omega⟩
  intro j hj
  rw [shift,clear,if_neg (by unfold leftCell at *;omega)]
  rfl

theorem Device.rightWrite (h : Device x o l n p a b c) (lt : m<n) :
    let j := site m+o
    x j=true ∧ Device (clear x j) o l m p a b c := by
  have t := h.apart
  obtain ⟨e,f⟩ := h.right.shorten lt
  have eq : shift (clear x (site m+o)) o=clear (shift x o) (site m) := by
    funext j
    simp only [shift,clear,Int.add_left_inj]
  rw [←eq] at f
  refine ⟨e,h.left.copy ?_,f,t⟩
  intro j hi
  exact if_neg (by unfold site;omega)

/-- At any restored checkpoint a single changed physical cell
can advance the write to the selected earlier sample. The complete
twenty-cell program is identical through that sample. -/
theorem Device.compare (h : Device x o l n p a b c) (lt : m<n) :
    let j := site m+o
    let y := clear x j
    let t := 1034240*m
    let u := frame (shift x o) t
    let v := frame (shift y o) t
    x j=true ∧ y j=false ∧ (∀ k≠j, y k=x k) ∧
    (∀ s≤t, ∀ i, 180≤i → i<200 → frame (shift x o) s i=frame (shift y o) s i) ∧
    frame u 1 200=false ∧ frame v 1 200=true ∧
    read (frame u 11)=raw a b c ∧ read (frame v 11)=(raw a b c+if p then 1 else 7)%8 := by
  obtain ⟨e,f⟩ := h.rightWrite lt
  obtain ⟨g,i,j⟩ := (h.right.restore (Nat.le_of_lt lt)).command
  obtain ⟨k,q,r⟩ := (f.right.restore (Nat.le_refl m)).command
  rw [decide_eq_false (by omega : n-m≠0)] at i
  rw [decide_eq_true (by omega : m-m=0)] at q
  rw [g,i] at j
  rw [k,q] at r
  refine ⟨e,if_pos rfl,fun _ ne => if_neg ne,?_,i,q,j.trans ?_,r⟩
  · intro s hs d lo hi
    exact (h.right.before s (by omega) _ lo hi).trans (f.right.before s hs d lo hi).symm
  cases a <;> cases b <;> cases c <;> rfl

theorem machine.run (w l n : Nat) (p a b c : Bool) (le : l≤w) (m : Nat) (hi : m≤n) :
    let t := 1034240*m
    let y := Rule30.run (machine w l n p a b c) t
    let z := shift y (originOf w+t)
    let hit := frame z 1 200
    Device y (originOf w+t) (l+m) (n-m) p a b c ∧
    y 200=decide (l+m≠0) ∧ hit=decide (m=n) ∧
    read z=raw a b c ∧ read (frame z 11)=(raw a b c+delta p hit)%8 :=
  (machine.ready w l n p a b c le).sample hi

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
