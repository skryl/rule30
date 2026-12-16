import Rule30.CopperWeftReference

/-! A positive return first changes the site-2 trace fifteen ticks after the final cut. Every negative return keeps that trace unchanged forever. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

open ForwardLoom.Toggle (join meet capture emerge passing caught)
open Rotor.Front.Pair.Compass.Queue.Flare (Wave Band flight flightTime)
open Rotor.Front.Pair.Compass.Queue.Flare.Column (incoming contact)
open Center.Reverse (word)
open ForwardLoom.Register (clip)

variable {x : Row} {b : State}

theorem latched (h : Packet x 0 b) (g : b≠.first) (t : Nat) :
    run (join x 0) t 2=ref (↑t) := by
  have q : Band (join x 0) 4 120 12 (capture 0) := by
    refine ⟨(meet x).1,?_⟩
    rw [(meet x).2,←clip _ _ (by decide : 8≤10)]
    change (capture 0).testBit (2+16*(word x (atSite 0) 10%2^8))=true
    have v := h.read
    cases b
    · contradiction
    · rw [show word x (atSite 0) 10=609 from v];decide +kernel
    · rw [show word x (atSite 0) 10=429 from v];decide +kernel
  rw [(caught q t).1 _ (by decide),departure]
  exact same (by omega)

theorem emitting (h : Packet x 0 .first) : Band (join x 0) 4 120 10 (emerge 0) := by
  refine ⟨(meet x).1,?_⟩
  rw [←clip _ _ (by decide : 10≤12),(meet x).2,←clip _ _ (by decide : 8≤10)]
  change (emerge 0).testBit ((2+16*(word x (atSite 0) 10%2^8))%2^10)=true
  rcases (show _ ∨ _ from h.read) with e|e <;> rw [e] <;> decide +kernel

theorem wave (h : Packet x 0 .first) : Wave (run (join x 0) 8) (site 0) 10 := by
  have p := passing (emitting h) (by decide : 8≤8)
  refine ⟨p.1.phase (by decide +kernel),?_⟩
  change (flight 10).testBit (word (run (join x 0) 8) 4 5)=true
  rw [←clip _ _ (by decide : 5≤10)]
  have a := p.2
  rw [show emerge 8=2^48 ||| 2^304 ||| 2^560 ||| 2^816 by decide +kernel] at a
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at a
  rw [show word (run (join x 0) 8) 4 10%2^5=16 by omega]
  decide

theorem unchanged (h : Packet x 0 .first) (t : Nat) (l : t<15) :
    run (join x 0) t 2=ref (↑t) := by
  rw [departure]
  by_cases a : t≤8
  · rw [(passing (emitting h) a).1 _ (by decide)]
    exact same (by omega)
  by_cases b : t=14
  · subst t
    exact contact ((wave h).run 6) (by decide)
  have v := incoming ((wave h).run (t-8)) (by unfold flightTime;omega)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at v
  rw [v]
  unfold Rotor.Front.Pair.Compass.Queue.Flare.Column.idle
    Rotor.Front.Pair.Compass.Queue.Flare.Column.offset site
  exact same (by omega)

theorem missing (h : Packet x 0 .first) : run (join x 0) 15 2=false :=
  contact ((wave h).run 7) (by decide)

end Rule30.Copper.Weft
