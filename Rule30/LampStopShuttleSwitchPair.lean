import Rule30.LampStopShuttleSwitchPlan

/-! A single generated bit is a physical substitution point.
There is no change to the unread packet train. -/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch
set_option Elab.async false
set_option maxHeartbeats 2800000

variable {x : Row} {u : Commands} {p b : Bool}

theorem Live.incoming (h : Live x (stateBit p) (entry b++u)) :
    Live (run x (216*index p b)) (trit.execute (stateBit p) (pre p b))
      (driver p b::0::(post p b++u)) := by
  rw [divide p b,List.append_assoc,List.cons_append,List.cons_append] at h
  rw [←firstLength p b]
  exact h.skip

theorem Live.fresh (h : Live x (stateBit p) (entry b++u)) :
    let t := wait p b
    let j := cell p b u.length
    run x (t-2) j=false ∧ run x (t-1) j=false ∧ run x t j=(!b) := by
  have q := h.incoming.pin (primer p b)
  dsimp only at *
  rw [←run_add,←run_add,←run_add,List.length_append] at q
  rw [wait,show 216*index p b+218-2=216*index p b+216 by omega,
      show 216*index p b+218-1=216*index p b+217 by omega]
  exact q

theorem Live.restore (h : Live x (stateBit p) (entry b++u)) (l : 1≤u.length) :
    Live (revise x p b u.length (reach p b)) (stateBit b) (post p b++u) := by
  have q := h.incoming.dispatch (primer p b) (by rw [List.length_append];omega)
  rw [exitRow,altered,←run_add,List.length_append] at q
  rw [revise,patch,reach,wait,if_neg (by omega),
      show 216*(index p b+2)-(216*index p b+218)=214 by omega]
  exact q

theorem Live.continueOn (h : Live x (stateBit p) (entry b++u)) (l : 1≤u.length) :
    Live (revise x p b u.length 3456) (stateBit (following p (!b))) u := by
  have q := (h.restore l).skip
  have a := lastLength p b
  have g := patchAfter x (wait p b) (cell p b u.length) (reach p b)
      (by unfold wait reach;omega)
  rw [revise,finalize,←g,shift,show reach p b+216*(post p b).length=3456 by unfold reach;omega] at q
  exact q

theorem Live.silence (h : Live x (stateBit p) (entry b++u)) (l : 1≤u.length)
    (t : Nat) (a : t<3456) : ¬pulse.fires (revise x p b u.length t) := by
  by_cases g : t≤reach p b
  · rw [revise,patchAlarm _ _ _ (by unfold cell origin;omega) _ (by unfold wait reach at *;omega)]
    exact h.quiet _ (by rw [List.length_append,span];omega)
  have d := lastLength p b
  have q := (h.restore l).quiet (t-reach p b) (by rw [List.length_append];unfold reach at *;omega)
  have z := patchAfter x (wait p b) (cell p b u.length) (reach p b)
      (by unfold wait reach;omega)
  rw [revise,←z,shift,Nat.add_sub_of_le (by omega)] at q
  exact q

theorem Live.inspect (h : Live x (stateBit p) (entry b++u)) (l : 1≤u.length)
    (k : Nat) (a : k<16) :
    read (revise x p b u.length (216*k)) (16+u.length-k)=issue (seen p b k) := by
  have d := lastLength p b
  rw [seen]
  split
  · rename_i g
    have q := h.viewAt k (by rw [span];exact a)
    rw [span] at q
    rw [revise,patch,if_pos (by unfold wait;omega)]
    exact q
  rename_i g
  have q := (h.restore l).viewAt (k-(index p b+2)) (by omega)
  have z := patchAfter x (wait p b) (cell p b u.length) (reach p b)
      (by unfold wait reach;omega)
  rw [revise,←z,shift,show reach p b+216*(k-(index p b+2))=216*k by unfold reach;omega,
      show (post p b).length+u.length-(k-(index p b+2))=16+u.length-k by omega] at q
  exact q

theorem Live.output (h : Live x (stateBit p) (entry b++u)) (l : 1≤u.length) :
    pair (revise x p b u.length) (16+u.length)=give p (!b) := by
  rw [pair,show 1512=216*7 by decide,show 3240=216*15 by decide,h.inspect l _ (by decide),
    h.inspect l _ (by decide),sameTape]

end Rule30.LampStop.Shuttle.Switch
