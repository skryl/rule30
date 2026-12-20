import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverGenerate
import Rule30.TwoBarrington

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Each question in the formula compiler becomes three unchanged copies of one input bit and eight constant bits. A two-bit prefix sets the start label. A fixed final action selects a high result for a true formula.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

namespace Lever

variable {b : Bool}

namespace Boolean
open Rule30.Two.Barrington (Pin Script)
open Rule30.Pulse.Five (Formula)
open Rule30.Two

variable {α : Type}

def block (p : Pin α) : Script α :=
  [.low,.low,.low,p,.low,.low,.high,p,.low,p,.low]

def letter (b : Bool) :=
  [false,false,false,b,false,false,true,b,false,b,false]

theorem correctLetter (b : Bool) (j : Digit) :
    result (letter b) j=Rule30.Two.Feedback.Five.act b j := by decide +revert +kernel

theorem readBlock (p : Pin α) (v : α → Bool) (j : Digit) :
    result ((block p).map (Barrington.read v)) j=Rule30.Two.Feedback.Five.act (Barrington.read v p) j :=
  correctLetter _ _

theorem readScript (w : Script α) (v : α → Bool) (j : Digit) :
    result ((w.flatMap block).map (Barrington.read v)) j=
      Rule30.Two.Feedback.Five.eval (w.map (Barrington.read v)) j := by
  induction w generalizing j with
  | nil => rfl
  | cons p w ih =>
    rw [List.flatMap_cons,List.map_append,join,readBlock,ih,List.map_cons,
      Rule30.Two.Feedback.Five.eval]

def script (f : Formula α) : Script α :=
  .low :: .high :: ((Barrington.script f).flatMap block ++ [.low])

def program (f : Formula α) (v : α → Bool) := (script f).map (Barrington.read v)
def initial (f : Formula α) (v : α → Bool) := board (program f v)

theorem size (f : Formula α) : (script f).length=3+11*(Barrington.script f).length := by
  have e (w : Script α) : (w.flatMap block).length=11*w.length := by
    induction w with
    | nil => rfl
    | cons p w ih =>
      rw [List.flatMap_cons,List.length_append,show (block p).length=11 from rfl,ih,
        List.length_cons,Nat.mul_succ,Nat.add_comm]
  simp only [script,List.length_cons,List.length_append,e,List.length_nil]
  omega

theorem computed (f : Formula α) (v : α → Bool) :
    result (program f v) 2=if f.eval v then 1 else 0 := by
  rw [program,script,List.map_cons,List.map_cons,result,result,Barrington.read,Barrington.read,
    show update true (update false 2)=1 from rfl,List.map_append,join,readScript]
  rw [←Barrington.program,Barrington.result]
  cases f.eval v <;> rfl

theorem output (f : Formula α) (v : α → Bool) :
    Rule30.run (initial f v) (cost (script f).length) (place (script f).length)=f.eval v := by
  have u := physical (program f v)
  rw [computed,show (program f v).length=(script f).length by simp [program]] at u
  rw [initial,u]
  cases f.eval v <;> rfl

theorem blanks (f : Formula α) (v : α → Bool) (p : Int)
    (l : p≤ -↑(16+span (script f).length:Nat) ∨ 0<p) : initial f v p=false :=
  outside (program f v) p (by simpa [program] using l)

theorem installed (f : Formula α) (v : α → Bool) :
    (sites (script f).length).map (initial f v)=(script f).map (Barrington.read v) := by
  have e := Lever.installed (program f v)
  rw [show (program f v).length=(script f).length by simp [program]] at e
  exact e

theorem literal (f : Formula α) (p : Int) :
    ∃a : Pin α,∀v,initial f v p=Barrington.read v a := by
  by_cases l : p ∈ sites (script f).length
  · obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp l
    have d := congrArg List.length (installed f (fun _ => false))
    rw [List.length_map,List.length_map] at d
    have g : i<(script f).length := d ▸ hi
    refine ⟨(script f)[i],?_⟩
    intro v
    have t := congrArg (fun w => w[i]?) (installed f v)
    dsimp only at t
    rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem g,e] at t
    exact Option.some.inj t
  let z : α → Bool := fun _ => false
  refine ⟨if initial f z p then .high else .low,?_⟩
  intro v
  have e := onlySites (program f v) (program f z) (by simp [program]) p
    (by simpa [program] using l)
  change initial f v p=initial f z p at e
  rw [e]
  cases initial f z p <;> rfl

end Boolean

end Lever

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
