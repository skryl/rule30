import Rule30.BobbinLogicBranchLaw

/-! Exact characterization of the possible tuples of five finite-depth
phase actions. The first cursor shift is a freely chosen sixth parameter. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (act rep)
set_option Elab.async false

def bump (i a : Digit) := rep (lever (3-i)) a.val

theorem bump.quiet (i a : Digit) : Quiet (bump i a) :=
  (lever.quiet _).rep _

theorem bump.jumpAt (i a j : Digit) :
    jump (sec (bump i a) j)=if j=i then a else 0 := by
  rw [bump,sec.rep (lever.quiet _),
      show sec (lever (3-i)) j=[j+(3-i)] from congrArg State.ones (lever.spec ..)]
  exact (show ∀x y z : Digit,jump (rep [z+(3-x)] y.val)=if z=x then y else 0 by decide) i a j

def bank (f : Digit → Digit) :=
  bump 0 (f 0)++bump 1 (f 1)++bump 2 (f 2)++bump 3 (f 3)++bump 4 (f 4)

theorem bank.quiet (f : Digit → Digit) : Quiet (bank f) :=
  ((((bump.quiet _ _).append (bump.quiet _ _)).append (bump.quiet _ _)).append (bump.quiet _ _)).append
    (bump.quiet _ _)

theorem bank.shifts (f : Digit → Digit) : Branch.shifts (sec (bank f))=f := by
  funext j
  have q (i : Digit) := bump.quiet i (f i)
  rw [Branch.shifts,bank,sec.append ((((q 0).append (q 1)).append (q 2)).append (q 3)),
      sec.append (((q 0).append (q 1)).append (q 2)),sec.append ((q 0).append (q 1)),sec.append (q 0)]
  simp only [joinJump,bump.jumpAt]
  have a : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide +revert
  have l (a : Digit) : 0+a=a := by decide +revert
  have r (a : Digit) : a+0=a := by decide +revert
  rcases a with rfl|rfl|rfl|rfl|rfl <;> simp [l,r]

theorem bank.agrees (g : Digit → Tape) (h : Compatible g) (i : Digit) :
    Match (sec (bank (Branch.shifts g)) i) (g i) := by
  have e := bank.shifts (Branch.shifts g)
  refine ⟨congrFun e i,?_⟩
  rw [necessary _ _,e,h i]

theorem quietProgram (n : Nat) (g : Digit → Tape) (h : Compatible g) :
    ∃w,Quiet w ∧ ∀i,Same n (sec w i) (g i) := by
  obtain ⟨w,q,_,e⟩ := changeAll n _ _ (bank.agrees g h)
  refine ⟨w++bank (shifts g),q.append (bank.quiet _),?_⟩
  intro i
  rw [sec.append q]
  exact e i

theorem rotate (s i : Digit) : send i (rep [3] s.val)=⟨i+s,[]⟩ := by
  decide +revert +kernel

def Programs (n : Nat) (s : Digit) (g : Digit → Tape) (w : Tape) :=
  ∀i (t : Tape), t.length=n → act w (i::t)=(i+s)::act (g i) t

theorem compile (n : Nat) (s : Digit) (g : Digit → Tape) (h : Compatible g) :
    ∃w,Programs n s g w := by
  obtain ⟨w,q,e⟩ := quietProgram n g h
  refine ⟨w++rep [3] s.val,?_⟩
  intro i t l
  rw [act,send.append,q,rotate]
  change (i+s)::act (sec w i++[]) t=_
  rw [List.append_nil,e i t l]

theorem characterize (n : Nat) (s : Digit) (g : Digit → Tape) :
    (∃w,Programs (n+2) s g w) ↔ Compatible g := by
  refine ⟨?_,compile _ _ _⟩
  rintro ⟨w,e⟩
  apply forced (w:=w) (n:=n)
  intro i t l
  have f := e i t l
  rw [act] at f
  exact (List.cons.inj f).2

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
