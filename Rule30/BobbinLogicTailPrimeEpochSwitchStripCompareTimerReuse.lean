import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareTimerMemory
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareFeedback

/-! The physical samples have the same interpretation as the general
two-position comparison with its western timer already zero. Two
separate light rays carry the calculated values back into the packet. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer

variable {x y : Row} {i : Int} {u : State}

private theorem port (x : Row) (t : Nat) (i : Int) :
    sample (Loop.frame x t i) 0=triple x i t := by
  rw [sample,triple,Loop.translated,Loop.translated,Loop.translated]

theorem interface (h : installed x i u) :
    sample (Loop.frame x 0 i) 0=report u.program true u.zero ∧
    (u.zero=false → sample (Loop.frame x 8 (i+8)) 0=report u.program true true) := by
  rw [port,port,compare h]
  refine ⟨rfl,?_⟩
  intro g
  rw [delayed h g]
  cases u.program <;> rfl

theorem programRay (s r c b : Bool) (g : installed x i ⟨s,r,c,b⟩)
    (h : installed y i ⟨!s,r,c,b⟩) (t : Nat) :
    Loop.lead (Rule30.run x t) (Rule30.run y t) (i+↑t) := by
  apply Loop.carry
  constructor
  · rw [(loaded g).2.1,(loaded h).2.1]
    change s≠(!s);cases s <;> decide
  intro j l
  rw [show j=i-1+↑((j-i-1).toNat+2:Nat) by omega,g,h]
  rfl

theorem flagRay (s r c b : Bool) (g : installed x i ⟨s,r,c,b⟩)
    (h : installed y i ⟨s,!r,c,b⟩) (t : Nat) :
    Loop.lead (Rule30.run x t) (Rule30.run y t) (i+2+↑t) := by
  apply Loop.carry
  constructor
  · rw [(loaded g).2.2.1,(loaded h).2.2.1]
    change r≠(!r);cases r <;> decide
  intro j l
  rw [show j=i-1+↑((j-i-3).toNat+4:Nat) by omega,g,h]
  rfl

theorem live (s r b : Bool) (g : installed x i ⟨s,r,false,b⟩)
    (h : installed y i ⟨!s,r,false,b⟩) :
    let t := (State.mk s r false b).gate
    Rule30.run x 4 (i+4)≠Rule30.run y 4 (i+4) ∧
      Rule30.run x t (i+↑t-1)=Rule30.run y t (i+↑t-1) ∧
      Rule30.run x (t+1) (i+↑t)≠Rule30.run y (t+1) (i+↑t) ∧
      Rule30.run x 256 (i+255)≠Rule30.run y 256 (i+255) ∧
      Rule30.run x 260 (i+260)≠Rule30.run y 260 (i+260) := by
  have a : Rule30.run x 4 (i+4)≠Rule30.run y 4 (i+4) := (programRay s r _ b g h 4).1
  have b₁ := writes g rfl
  have b₂ := writes h rfl
  have e : ∀v w : Bool, v≠w → (b ^^ !v)≠(b ^^ !w) := by cases b <;> decide
  have separate {a b c d : Bool} (l : a=b) (r : c=d) (h : b≠d) : a≠c :=
    fun m => h (l.symm.trans (m.trans r))
  have k := separate b₁.2.1 b₂.2.1 (e _ _ a)
  exact ⟨a,b₁.1.trans b₂.1.symm,k,
    separate (retainedWrite g rfl).1 (retainedWrite h rfl).1 k,
    (programRay s r _ b g h 260).1⟩

theorem alternating (a : u.hold=false) (m : Nat) :
    (u.series (m+1)).release=(if (u.series m).release=9 then 17 else 9) := by
  have h := ((u.series m).running ((u.holdPin m).trans a)).2.1
  rw [State.series,State.release,h,State.release]
  cases (u.series m).zero <;> rfl

private theorem four : ∀s r c b : Bool,
    let p := State.mk s r c b
    p.next.next.next.next=p := by decide +kernel

theorem bounded (u : State) (m : Nat) : u.series (m+4)=u.series m := by
  rw [State.series,State.series,State.series,State.series]
  cases u.series m
  exact four _ _ _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer
