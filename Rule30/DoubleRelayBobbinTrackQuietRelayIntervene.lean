import Rule30.DoubleRelayBobbinTrackQuietRelayMount

/-! One command cell or, when the two rails are aligned, an arbitrary
series of later two-cell interventions. These are causal diagnostics
on the installed row. No western repair is applied in the run. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Quick.Seven.Library.Steer
set_option Elab.async false

def edit (d n i : Nat) (x : Row) (s : Nat) :=
  if s<2*i then run x s else run (Beam.veto x (2*i) (site d n i)) (s-2*i)

def play (d n i : Nat) (x : Row) (ps : Spare.Edits) (s : Nat) :=
  if s<2*i then run x s else Spare.play (depth d+i) n ps i (run x (2*i)) (s-2*i)

variable {x : Row} {d n i : Nat} {b : Bool}

theorem Pair.before (h : Pair (run x (2*i)) (site d n i) d b) (s : Nat) (l : s<2*i) :
    run (install d n i x) s 73=Welcome.field s 73 := by
  have p := Welcome.before (endTick d i) n (install d n i x) s (by have := time d i;omega)
  rwa [arranged h.window] at p

theorem Pair.toggles (h : Pair (run x (2*i)) (site d n i) d b) :
    let y := install d n i x
    (∃s,Welcome.five (fun t => edit d n i y t 73) s) ↔ ¬Welcome.seen y := by
  let y := install d n i x
  let r := site d n i
  let z := Back.repair y (2*i) r (Beam.veto y (2*i) r)
  have e : run z (2*i)=Beam.veto y (2*i) r :=
    (Back.restore (x:=y) (y:=Beam.veto y (2*i) r) (r:=r)
      (fun j p => if_neg (by omega))).1
  have g : Window (run z (2*i)) d n i (accept d (!b)) := by
    rw [e]
    have u : Head (Beam.veto y (2*i) r) (ray d n i) d (!b) := h.start.flip
    apply u.window
    intro j l
    rw [Beam.veto,if_neg (by unfold r site pad;split <;> omega)]
    exact Pair.west j l
  have f : (fun t => edit d n i y t 73)=Welcome.line z := by
    funext t
    rw [edit]
    split
    next l =>
      rw [h.before t l,←arranged g]
      exact (Welcome.before _ _ _ _ (by have := time d i;omega)).symm
    next l =>
      change run (Beam.veto y (2*i) r) (t-2*i) 73=_
      rw [←e,←run_add,Nat.add_sub_of_le (by omega)]
      rfl
  intro y'
  change (∃s,Welcome.five (fun t => edit d n i y t 73) s) ↔ _
  rw [f]
  change Welcome.seen z ↔ ¬Welcome.seen (install d n i x)
  rw [(output g).1,(output h.window).1]
  unfold accept
  split <;> cases b <;> decide

theorem Pair.live (h : Pair (run x (2*i)) (site d n i) d b) (l : d%4≤1) :
    Spare.Live (run (install d n i x) (2*i)) (depth d+i) n i b (decide (d%4=0)) := by
  have w := h.start
  have q := h.room
  have t : pad d=2 := if_neg (by omega)
  have r : Spare.against (depth d+i) n i+↑(d%4)=ray d n i+pad d+↑d := by
    have e := Spare.near (n:=n) (show i≤depth d+i by omega)
    unfold ray
    unfold Spare.distance depth at *
    omega
  refine ⟨⟨by omega,?_,?_⟩,?_,?_,⟨_,0,fun j _ => rfl⟩⟩
  · rw [Nat.add_sub_cancel]
    exact w.slot (by omega)
  · exact h.window.west
  · by_cases g : d%4=0
    · rw [decide_eq_true g,show Spare.against (depth d+i) n i=ray d n i+pad d+↑d by omega,w.mark]
    rw [decide_eq_false g,w.gap _ (by omega) (by omega)]
  by_cases g : d%4=0
  · rw [show Spare.against (depth d+i) n i=ray d n i+pad d+↑d by omega,w.next]
  rw [show Spare.against (depth d+i) n i+1=ray d n i+pad d+↑d by omega,w.mark]

theorem Pair.replay (h : Pair (run x (2*i)) (site d n i) d b) (l : d%4≤1)
    (ps : Spare.Edits) (e : ps.length≤depth d+1) :
    let r := Spare.tally b (decide (d%4=0)) ps
    (∃s,Welcome.five (fun t => play d n i (install d n i x) ps t 73) s) ↔ r.1=r.2 := by
  have a : (fun t => play d n i (install d n i x) ps t 73)=
      Spare.hear i (Spare.play (depth d+i) n ps i (run (install d n i x) (2*i))) := by
    funext t
    rw [play,Spare.hear]
    split
    next z => exact h.before _ z
    rfl
  intro r
  rw [a]
  exact (h.live l).replay ps (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
