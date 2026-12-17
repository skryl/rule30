import Rule30.BobbinLogicBranchIndex

/-! At depth n+1 with n positive, the possible actions are in bijection
with one digit and a vector of exactly 5^n digits. Every vector occurs
and any difference in these data changes a real phase action. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
set_option Elab.async false

abbrev Code (n : Nat) := Digit × (Fin (5^n) → Digit)

def code (n : Nat) (w : Tape) : Code n := (jump w,fun k => read n w k.val)

theorem code.onto (n : Nat) (c : Code n) : ∃w,code n w=c := by
  let z : Fin (5^n) := ⟨0,Nat.pow_pos (by decide)⟩
  let f : Table := fun p j =>
    if h : index p j<5^n then c.2 ⟨index p j,h⟩ else 0
  obtain ⟨w,d,m,e⟩ := table n c.1 (c.2 z) f
  refine ⟨w,Prod.ext d ?_⟩
  funext k
  change read n w k.val=c.2 k
  by_cases a : k.val=0
  · rw [a,read.zero,m,show z=k from Fin.ext a.symm]
  obtain ⟨p,j,l,h,t⟩ := index.covers n k.val (by omega) k.isLt
  rw [←t,read.free w l h,show labels w p j=f p j from e p l j h]
  simp only [f,dif_pos (index.bound l h)]
  exact congrArg c.2 (Fin.ext t)

theorem code.classifies (n : Nat) (u v : Tape) :
    code (n+1) u=code (n+1) v ↔ Same (n+2) u v := by
  rw [same_iff]
  constructor
  · intro e
    have q (k : Nat) (l : k<5^(n+1)) : read (n+1) u k=read (n+1) v k :=
      congrFun (congrArg Prod.snd e) ⟨k,l⟩
    refine ⟨⟨congrArg Prod.fst e,q 0 (Nat.pow_pos (by decide))⟩,?_⟩
    intro p l j h
    have a := q _ (index.bound l h)
    rw [read.free u l h,read.free v l h] at a
    exact a
  rintro ⟨e,h⟩
  refine Prod.ext e.1 ?_
  funext k
  change read (n+1) u k.val=read (n+1) v k.val
  by_cases a : k.val=0
  · rw [a,read.zero,read.zero,e.2]
  obtain ⟨p,j,l,d,t⟩ := index.covers (n+1) k.val (by omega) k.isLt
  rw [←t,read.free u l d,read.free v l d]
  exact h _ l _ d

theorem exactCode (n : Nat) :
    (∀c : Code (n+1), ∃w,code (n+1) w=c) ∧
    (∀u v,code (n+1) u=code (n+1) v ↔ Same (n+2) u v) :=
  ⟨code.onto _,code.classifies _⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
