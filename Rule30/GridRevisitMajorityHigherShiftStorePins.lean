import Rule30.GridRevisitMajorityHigherShiftStoreLiteral

/-!
Two literal cells enter the protected register on an otherwise
fixed row. The east is blank. A second entrance accepts the live
output of any earlier instruction with an arbitrary eastern wake.
Its single isolated literal is at the 175-tick cut.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Diagonal (Tape)
open Diagonal.Packets (readAt)
open LampStop.Borrow.Script (code)
open Word (Line)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option Elab.async false

def clear (g : Bool) : Data := ⟨90,2*g.toNat⟩
def bare (u : Bool) := field u++(Register.pulses "303"++hold)
def bareRow (p : Int) (g u : Bool) (f : Tape) := entry p g (prepend (bare u) f)
def firing (u : Bool) := field u++(Register.pulses "03003"++hold)
def source (u : Bool) := code anchor++firing u

theorem cold : ∀g u : Bool,90≤(feed (clear g) (bare u)).width ∧
    ((feed (clear g) (bare u)).bits &&& mask)=slice g u := by decide +kernel
theorem warm : ∀g u : Bool,90≤(feed (initial g) (source u)).width ∧
    ((feed (initial g) (source u)).bits &&& mask)=slice g u := by decide +kernel

variable {x : Row} {p : Int} {g u : Bool} {f : Tape}

theorem sources (p : Int) (g u : Bool) (f : Tape) :
    bareRow p g u f (p+1)=g ∧ bareRow p g u f (p-17)=u ∧
      ∀i>p+1,bareRow p g u f i=false := by
  refine ⟨?_,?_,?_⟩
  · rw [bareRow,entry,if_neg (by omega),if_pos rfl]
  · rw [bareRow,bare,joined,literalPin]
  intro i l
  rw [bareRow,entry,if_neg (by omega),if_neg (by omega)]

theorem fixed (p : Int) (g u h v : Bool) (f : Tape) (i : Int) (a : i≠p+1) (b : i≠p-17) :
    bareRow p g u f i=bareRow p h v f i := by
  rw [bareRow,bareRow,bare,bare,joined,joined,literalOnly p g v u,
    plant,HiddenTile.Relay.put,if_neg b,entry,entry,if_neg a,if_neg a]
  simp only [joined]

theorem initialLoaded (p : Int) (g u : Bool) (f : Tape) : Loaded (bareRow p g u f) p (clear g) := by
  intro i _
  rw [bareRow,entry,if_neg (by omega)]
  have z : (clear g).bits=if g then 2^1 else 0 := by cases g <;> rfl
  rw [z]
  by_cases e : i=1
  · subst i;rw [Int.natCast_one,if_pos rfl]
    cases g <;> rfl
  rw [if_neg (by omega)]
  cases g
  · simp
  rw [if_pos rfl,Nat.testBit_two_pow]
  simp [e,Ne.symm e]

theorem installed (p : Int) (g u : Bool) (f : Tape) :
    Held (run (bareRow p g u f) 146) (p-146) g u f := by
  have a : Supply (bareRow p g u f) p (bare u) f := entrance ..
  have d := trim (evolve (initialLoaded p g u f) a.first) (cold g u).1 (cold g u).2
  have w := a.later
  have l : (bare u).length=146 := by cases u <;> rfl
  rw [l,show (↑(146:Nat):Int)=146 by rfl] at d w
  exact ⟨d,w⟩

theorem generated (h : Line x p (false,g) (prepend (source u) f)) :
    Held (run x 323) (p-323) g u f := by
  have a : Supply x p (source u) f := h.supply
  have z := beginAt (show LampStop.Borrow.Port x p g (source u)
    from ⟨a.first,by simpa [readAt,run] using h.pair⟩)
  have d := trim (evolve z a.first) (warm g u).1 (warm g u).2
  have w := a.later
  have l : (source u).length=323 := by cases u <;> rfl
  rw [l,show (↑(323:Nat):Int)=323 by rfl] at d w
  exact ⟨d,w⟩

theorem generatedChange (h : Line x p (false,g) (prepend (source u) f)) (v : Bool) :
    let y := plant (run x 175) (p-175) v
    Held (run y 148) (p-323) g v f := by
  have a : Supply x p (code anchor) (prepend (firing u) f) := by
    rw [Supply,h.supply,source,joined]
  have z := beginAt (show LampStop.Borrow.Port x p g (code anchor)
    from ⟨a.first,by simpa [readAt,run] using h.pair⟩)
  have b := evolve z a.first
  have c := a.later
  rw [show (code anchor).length=175 by rfl,show (↑(175:Nat):Int)=175 by rfl] at b c
  let y := plant (run x 175) (p-175) v
  have j : Loaded y (p-175) (feed (initial g) (code anchor)) := by
    intro i l
    rw [show y=plant (run x 175) (p-175) v by rfl,plant,HiddenTile.Relay.put,if_neg (by omega)]
    exact b i l
  rw [firing,joined] at c
  have i : Supply y (p-175) (firing v) f := by
    rw [Supply,firing,joined]
    exact rewriteField (show Supply _ _ (field u) _ from c) v
  have d := evolve j i.first
  have s := i.later
  have l : (firing v).length=148 := by cases v <;> rfl
  rw [l,show p-175-↑(148:Nat)=p-323 by omega] at d s
  have w := warm g v
  rw [source,feed,List.foldl_append] at w
  exact ⟨trim d w.1 w.2,s⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
