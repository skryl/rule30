import Rule30.BobbinRelayRailTwentyThreeWatchFirst
import Rule30.BobbinRelayRailTwentyThreeClip

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Watch
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 512

/-!
Every bit of a finite eastern installation has an eventual departure
at its own window. Each earlier observation is a correct clock word.
-/

theorem first (k : Nat) (a : Data) (i : Nat) :
    ∃ t, 23*k<t ∧ t≤46*jump (23*k+186*i+91) ∧
      alarm (seen (frame (clip k a) t) (0-372*↑i))=true ∧
      decode (seen (frame (clip k a) t) (0-372*↑i))=state (a i) t ∧
      ∀u<t,seen (frame (clip k a) u) (0-372*↑i)=code (state (a i) u) := by
  let r := 23*k+186*i+91
  let s := 0-372*(i:Int)
  let x := clip k a
  have h (t : Nat) (l : t≤23*k) :
      seen (frame x t) s=code (state (a i) t) := by
    refine Eq.trans ?_ (at_tick (load 0 a) i t)
    funext j
    exact safe k a t l (s-171-↑j.val) (by unfold s;omega)
  have e : seen (frame x (46*jump r)) s=seen (frame x 2) s := by
    funext j
    rw [show 46*jump r=0+23*(2*jump r) by omega]
    exact later (k:=r) (clipped k a) (by unfold s r;omega) 0 2
  by_cases q : seen (frame x 2) s=code (state (a i) 2)
  · apply depart h
    intro u
    have eq := congrArg decode (u.symm.trans (e.trans q))
    rw [decodes,decodes] at eq
    have w := congrArg (fun z : State => z.2.val) eq
    change 46*jump r%23=2 at w
    omega
  obtain ⟨t,lo,hi,al,de,pr⟩ := depart h q
  have j := jump_eq r
  exact ⟨t,lo,show t≤46*jump r by omega,al,de,pr⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Watch
