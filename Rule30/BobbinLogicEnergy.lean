import Rule30.BobbinLogicBranchFeedback

/-! The exact number of emitted highs is a nonnegative martingale
under the five equally weighted entering cursors. A varying child
shift forces at least one strict drop in this number. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Branch (sec jump)
set_option Elab.async false

def mass : Tape → Nat
  | [] => 0
  | r::w => (put 0 r).length + mass w

def threes : Tape → Nat
  | [] => 0
  | r::w => (if r=3 then 1 else 0) + threes w

theorem mass.join (a b : Tape) : mass (a++b)=mass a+mass b := by
  induction a with
  | nil => rw [List.nil_append,mass,Nat.zero_add]
  | cons r a ih => rw [List.cons_append,mass,ih,mass,Nat.add_assoc]

theorem threes.join (a b : Tape) : threes (a++b)=threes a+threes b := by
  induction a with
  | nil => rw [List.nil_append,threes,Nat.zero_add]
  | cons r a ih => rw [List.cons_append,threes,ih,threes,Nat.add_assoc]

theorem threes.cursor (w : Tape) : phase (threes w)=jump w := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    change phase (threes (r::w))=Affine.jump r+jump w
    rw [threes,Affine.jump]
    split
    · rw [Nat.add_comm,phase.add,ih,(show ∀x : Digit,x+1=1+x by decide)]
    rw [Nat.zero_add,ih,(show ∀x : Digit,0+x=x by decide)]

theorem first (r : Digit) (w : Tape) (i : Digit) :
    sec (r::w) i=put i r++sec w (next i r) := by
  rw [sec,send.cons];rfl

theorem mass.length (w : Tape) (i : Digit) : (sec w i).length=mass w := by
  induction w generalizing i with
  | nil => rfl
  | cons r w ih =>
    rw [first,List.length_append,ih,mass,
      (show ∀a b : Digit,(put a b).length=(put 0 b).length by decide)]

theorem mass.bound (w : Tape) : mass w ≤ 2*w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons r w ih =>
    rw [mass,List.length_cons]
    have h := (show ∀a : Digit,(put 0 a).length≤2 by decide) r
    omega

theorem letter (i r : Digit) :
    mass (put i r)+threes (put i r)=(put 0 r).length+threes (put (i-1) r) := by
  decide +revert +kernel

theorem balance (w : Tape) (i : Digit) :
    mass (sec w i)+threes (sec w i)=mass w+threes (sec w (i-1)) := by
  induction w generalizing i with
  | nil => rfl
  | cons r w ih =>
    rw [first,first,mass.join,threes.join,threes.join,mass,
        (show ∀a b : Digit,next (a-1) b=next a b-1 by decide) i r]
    have a := letter i r
    have b := ih (next i r)
    omega

def sum (f : Digit → Nat) := f 0+f 1+f 2+f 3+f 4

theorem fair (w : Tape) : sum (fun i => mass (sec w i))=5*mass w := by
  have a : mass (sec w 0)+threes (sec w 0)=mass w+threes (sec w 4) := balance w 0
  have b : mass (sec w 1)+threes (sec w 1)=mass w+threes (sec w 0) := balance w 1
  have c : mass (sec w 2)+threes (sec w 2)=mass w+threes (sec w 1) := balance w 2
  have d : mass (sec w 3)+threes (sec w 3)=mass w+threes (sec w 2) := balance w 3
  have e : mass (sec w 4)+threes (sec w 4)=mass w+threes (sec w 3) := balance w 4
  simp only [sum];omega

def Responsive (w : Tape) := ∃i j,jump (sec w i)≠jump (sec w j)

theorem flat {w : Tape} (p : ∀i,mass w≤mass (sec w i)) :
    ∀i,threes (sec w i)=threes (sec w 0) := by
  have e (i : Digit) : threes (sec w i) ≤ threes (sec w (i-1)) := by
    have a := balance w i
    have b := p i
    omega
  have a : threes (sec w 0)≤threes (sec w 4) := e 0
  have b : threes (sec w 1)≤threes (sec w 0) := e 1
  have c : threes (sec w 2)≤threes (sec w 1) := e 2
  have d : threes (sec w 3)≤threes (sec w 2) := e 3
  have f : threes (sec w 4)≤threes (sec w 3) := e 4
  intro i
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +revert
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> omega

theorem drop {w : Tape} (h : Responsive w) : ∃i,mass (sec w i)<mass w := by
  apply Classical.byContradiction
  intro p
  obtain ⟨i,j,g⟩ := h
  have d := flat (w:=w) (fun k => Nat.le_of_not_lt (fun c => p ⟨k,c⟩))
  exact g (by rw [←threes.cursor,←threes.cursor,d i,d j])

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
