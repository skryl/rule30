import Rule30.BobbinLogicReturnCyclerTwinStreamRun

/-! Each bit adds one register to the other. The ordered pair
of generated counts starting at (1,1) uniquely determines all
the input bits. Both registers are ordinary counts in the bank. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

abbrev Pair := Nat × Nat

def tally : Word → Pair
  | [] => (0,0)
  | false::w => ((tally w).1+1,(tally w).2)
  | true::w => ((tally w).1,(tally w).2+1)

def add : Bool → Pair → Pair
  | false,(x,y) => (x+y,y)
  | true,(x,y) => (x,x+y)

def execute (s : Pair) : Word → Pair
  | [] => s
  | b::w => execute (add b s) w

theorem size (v : Word) : v.length=(tally v).1+(tally v).2 := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> simp only [List.length_cons,tally] <;> omega

theorem tallyStep (v : Word) (b : Bool) : tally (v.flatMap (change b))=add b (tally v) := by
  induction v with
  | nil => cases b <;> rfl
  | cons x v ih =>
    rw [List.flatMap_cons]
    cases b <;> cases x <;>
      simp only [change,List.cons_append,List.nil_append,tally,ih,add] <;>
        apply Prod.ext <;> dsimp <;> omega

theorem tallyRun (v w : Word) : tally (run v w)=execute (tally v) w := by
  induction w generalizing v with
  | nil => rfl
  | cons b w ih => rw [run,ih,tallyStep,execute]

def seed : Word := [false,true]

def decode : Word → Pair
  | [] => (1,1)
  | b::w => add b (decode w)

theorem positive (w : Word) : 0<(decode w).1 ∧ 0<(decode w).2 := by
  induction w with
  | nil => exact ⟨by decide,by decide⟩
  | cons b w ih => cases b <;> simp only [decode,add] <;> omega

theorem distinguish (v w : Word) (h : decode v=decode w) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w =>
      have j := positive w
      cases b <;> simp only [decode,add,Prod.mk.injEq] at h <;> omega
  | cons a v ih =>
    have i := positive v
    cases w with
    | nil => cases a <;> simp only [decode,add,Prod.mk.injEq] at h <;> omega
    | cons b w =>
      have j := positive w
      cases a <;> cases b <;> simp only [decode,add,Prod.mk.injEq] at h
      · exact congrArg (false::·) (ih w (Prod.ext (by omega) (by omega)))
      · omega
      · omega
      · exact congrArg (true::·) (ih w (Prod.ext (by omega) (by omega)))

theorem newest (v : Word) (b : Bool) :
    tally (run seed (v++[b]))=add b (tally (run seed v)) := by
  rw [runJoin,run,run,tallyStep]

theorem counted (w : Word) : tally (run seed w)=decode w.reverse := by
  suffices ∀v : Word,tally (run seed v.reverse)=decode v by
    simpa using this w.reverse
  intro v
  induction v with
  | nil => rfl
  | cons b v ih => rw [List.reverse_cons,newest,ih,decode]

theorem faithful (v w : Word) (h : tally (run seed v)=tally (run seed w)) : v=w := by
  rw [counted,counted] at h
  simpa using congrArg List.reverse (distinguish _ _ h)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
