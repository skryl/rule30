import Rule30.GridRevisitMajoritySignedZeroTrack

/-!
A reversible operation on two freshly generated adjacent bits,
then a conditional copy of the low digit beside a third digit.
The next bit uses all three. Only a five-cell memory prefix is needed,
with no assumptions on either infinite continuation of the contact.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero
open RingScan (Tape)
open Higher.Shift (behind)
open HiddenTile.Relay (put)
set_option Elab.async false

def Five (s : Tape) (h k : Bool) :=
  s 0=h ∧ s 1=false ∧ s 2=h ∧ s 3=(h ^^ k) ∧ s 4=(!h && k)

structure Issued (x : Row) (p : Int) (b h k : Bool) : Prop where
  far : x (p-4)=h
  next : x (p-3)=k
  low : x (p-2)=false
  high : x (p-1)=true
  data : x p=(!h)
  zero : x (p+1)=false
  flag : x (p+2)=b

structure Gate (x : Row) (p : Int) (b h k : Bool) : Prop where
  pair : (step x p,step x (p+1))=(h,!h ^^ b)
  copy : (run x 2 (p-1),run x 2 p)=(k,b && !h)
  mixed : run x 3 (p-1)=(!h && (k || !b))

variable {x : Row} {p : Int} {b h k : Bool} {s : Tape}

theorem Contact.issue (g : Contact x p b s) (d : Five s h k) :
    Issued (run x 1) p b h k := by
  rw [←g.stored] at d
  simp only [Five,behind,Int.natCast_zero,Int.sub_zero,Int.natCast_one,
    show p-1-1=p-2 by omega,show p-1-↑(2:Nat)=p-3 by omega,
    show p-1-↑(3:Nat)=p-4 by omega,show p-1-↑(4:Nat)=p-5 by omega] at d
  obtain ⟨a,u,q,c,e⟩ := d
  refine ⟨?_,?_,?_,?_,?_,congrArg Prod.fst g.pulse,congrArg Prod.snd g.pulse⟩
  all_goals
    simp only [run,step,show p-4-1=p-5 by omega,show p-4+1=p-3 by omega,
      show p-3-1=p-4 by omega,show p-3+1=p-2 by omega,
      show p-2-1=p-3 by omega,show p-2+1=p-1 by omega,
      show p-1-1=p-2 by omega,show p-1+1=p by omega,
      a,u,q,c,e,g.lead,g.side]
    cases h <;> cases k <;> rfl

theorem Issued.change (g : Issued x p b h k) (c : Bool) :
    Issued (put x (p+2) c) p c h k := by
  constructor <;> simp (disch := omega) only [put,if_neg,ite_true,g.far,g.next,g.low,
    g.high,g.data,g.zero]

theorem Issued.execute (g : Issued x p b h k) : Gate x p b h k := by
  constructor
  all_goals
    simp only [run,step,show p-3-1=p-4 by omega,show p-3+1=p-2 by omega,
      show p-2-1=p-3 by omega,show p-2+1=p-1 by omega,
      show p-1-1=p-2 by omega,show p-1+1=p by omega,show p+1-1=p by omega,
      show p+1+1=p+2 by omega,g.far,g.next,g.low,g.high,g.data,g.zero,g.flag]
    cases b <;> cases h <;> cases k <;> rfl

theorem Contact.controls (g : Contact x p b s) (d : Five s h k) (c : Bool) :
    let y := run x 1
    (y (p+1),y (p+2))=(false,b) ∧
      Gate y p b h k ∧ Gate (put y (p+2) c) p c h k :=
  ⟨g.pulse,(g.issue d).execute,((g.issue d).change c).execute⟩

theorem Gate.reuse (g : Gate x p b h k) (c : Bool) :
    let y := step x
    step (put y (p+1) c) p=(run x 2 p ^^ (!h && (y (p+1) ^^ c))) := by
  have a : step x p=h := congrArg Prod.fst g.pair
  have q (y : Row) : step (put y (p+1) c) p=(step y p ^^ (!y p && (y (p+1) ^^ c))) := by
    simp (disch := omega) only [step,put,if_neg,ite_true,localRule]
    exact (by decide : ∀u v b c : Bool,
      (u ^^ (v || c))=(u ^^ (v || b) ^^ ((!v) && (b ^^ c)))) _ _ _ _
  dsimp only
  rw [q,a]
  rfl

end Rule30.Grid.Revisit.Majority.Signed.Zero
