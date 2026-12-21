import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagStock

/-!
Expose the weighted formula accumulator before the terminal query.
The outgoing state, prefix size and two-tick placement hold for any
continuation. The count itself remains on the moving boundary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Flag.Stem
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

def width (u : Tally.Program α) := 36+Tally.width (Tally.code u)
def fee (u : Tally.Program α) := 1+Tally.fee (Tally.code u)

def feed (a : α → Bool) (u : Tally.Program α) (s : Tape) :=
  Rec.concat Finger.header 36 (tape (Weight.layout (Tally.script a (Tally.code u))) s)

theorem shape (a : α → Bool) (u : Tally.Program α) : Prefix (feed a u) (width u) := by
  rw [width,←(Tally.fixed a (Tally.code u)).1,←Weight.span_layout]
  exact (Trio.Logic.fixed Finger.header 36).thenDo (tiles _)

theorem init (a : α → Bool) (u : Tally.Program α) (s : Tape) :
    Weight.State (feed a u s) (width u) (fee u+Tally.total a u) 2 := by
  have v := Tally.all a u 0
  rw [Nat.zero_add] at v
  obtain ⟨r,h,g⟩ := Weight.whole _ v.safe
  obtain ⟨w,c⟩ := Tally.fixed a (Tally.code u)
  rw [v.count,c,Nat.zero_add] at h
  rw [w,v.next,h] at g
  have d : drop (feed a u s) 36=tape (Weight.layout (Tally.script a (Tally.code u))) s :=
    Rec.tail _ _ _
  have f : Future (feed a u s) 36 (history.reverse++pattern 2) := by
    refine Race.Guard.agree (by decide) (Finger.start []) ?_
    intro i l
    rw [feed,Finger.prepare,Rec.concat,Rec.concat,if_pos l,if_pos l]
  obtain ⟨t₀,l⟩ := Live.split f
  have t : Weight.State (feed a u s) 36 1 2 := ⟨t₀,⟨l⟩⟩
  have e := Weight.cross g (by decide) t d
  rw [fee,Nat.add_assoc]
  exact ⟨e.1,e.2⟩

theorem wire (u : Tally.Program α) (j : Nat) (h : j<width u) :
    ∃q : Pin α,∀a s,steps (feed a u s) 2 j=Positive.load a q := by
  obtain ⟨q,e⟩ := Input.pin u j
  refine ⟨q,fun a s => Eq.trans ?_ (e a)⟩
  apply Machine.Fixed.tickSame (n:=width u) _ _ _ h
  intro y hy
  rw [feed,Input.seed,Rec.concat,Rec.concat]
  split
  · rfl
  exact Prime.early _ _ _ _ (by
    rw [Weight.span_layout,(Tally.fixed a (Tally.code u)).1];unfold width at hy;omega)

end Field.Pair.Prime.SixPulse.Command.Flag.Stem
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
