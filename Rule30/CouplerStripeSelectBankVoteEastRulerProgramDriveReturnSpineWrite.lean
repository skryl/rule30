import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineLane
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineFront

/-! A higher rank receives its own complemented bit and an
earlier rank's data in succession. Their XOR is the literal
guard for the next physical transfer, with no timing test
or readback supplied to the initial row. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def due (s l d : Nat) := pulse s l*(2*d+1)
def blankGap (x : Row) (o r : Int) := ∀i : Int,r<i → i<o → x i=false

structure Write (x : Row) (j t : Nat) (o r : Int) (b d : Bool) : Prop where
  width : r<o
  initial : x o=b ∧ x r=d
  source : right x t o=b
  target : right x t r=(!d)
  quiet : air x t o r
  earlier : ∀n,n<wait o r → right x (t+n) r=(!d)
  arrives : right x (t+wait o r) r=(!d ^^ b)
  drives : Send x j (r-1) (t+wait o r) (right x (t+wait o r) (r-1)) (!d ^^ b)

variable {x : Row} {j t s k l : Nat} {o r m : Int} {b d : Bool} {q : Nat → Bridge.Point}

theorem Mark.odd (v : Mark x t o) (k : Nat) : Mark x (t*(2*k+1)) o := by
  refine ⟨v.same.times _,?_⟩
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc]
  exact ((v.same.double.times k).later t o (Int.le_refl _)).trans v.diff

theorem startChain (h : Flow.Beacon x j) (e : Flow.Edge x m)
    (l : r<↑j) (g : right x t r=b) :
    Send x j (r-1) t (right x t (r-1)) b := by
  have v := proceeds h (i:=r-1) (by omega) e t
  have f : Flow.output x j (r-1) t 0=right x t (r-1) := by
    rw [Flow.output,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero]
  refine ⟨rfl,by rwa [Int.sub_add_cancel],f,?_,?_,v⟩
  · rw [Flow.immediate (v.issued 0).toFirst,Flow.date,Flow.site,Int.natCast_zero,
      Int.sub_zero,Int.sub_add_cancel,g]
  rw [v.handoff 0,f,Flow.operand,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero]

theorem deliver (h : Flow.Beacon x j) (e : Flow.Edge x m)
    (p : Mark x t r) (u : r<↑j) (w : r<o) (z : blankGap x o r)
    (f : x (o+1)=false ∨ r+2*↑(wait o r)=o)
    (a : x o=b) (v : x r=d) : Write x j t o r b d := by
  have g : air x t o r := by
    intro i l k
    rw [p.same _ (by omega),z _ l k]
  have c := p.diff.trans (congrArg Bool.not v)
  have y := (p.same o (by omega)).trans a
  have result : right x (t+wait o r) r=(!d ^^ b) := by
    rw [arrival g w,mask,c,y]
    rcases f with f|f
    · rw [p.same (o+1) (by omega),f,Bool.and_false,Bool.or_false]
    rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false]
  refine ⟨w,⟨a,v⟩,y,c,g,?_,result,startChain h e u result⟩
  intro n l
  exact (early g (Int.le_refl _) (by unfold wait at l;omega)).trans c

theorem Field.transmit (a : Field x s q) (h : Flow.Beacon x j) (e : Flow.Edge x m)
    (p : k<l) (z : blankGap x (Bridge.marker (q k)) (Bridge.marker (q l)))
    (f : x (Bridge.marker (q k)+1)=false) (n : Nat) :
    Write x j (due s l n) (Bridge.marker (q k)) (Bridge.marker (q l))
      (x (Bridge.marker (q k))) (x (Bridge.marker (q l))) :=
  deliver h e ((a.mark l).odd n) (by have := a.deep l;omega) (a.nearer p) z
    (.inl f) rfl rfl

theorem Write.match (v : Write x j t o r b d) :
    Flow.pause x j (r-1) (t+wait o r) 0=0 ↔ b≠d := by
  rw [v.drives.decision]
  cases b <;> cases d <;> decide

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
