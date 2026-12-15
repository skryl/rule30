import Rule30.TwoFiveMuxFork

/-!
A single edit at the preceding strobe changes a later device input.
For a low-to-high transition, the ordinary five-state device receives
state zero. Its comparison copy receives state four after altering
just one physical write twelve or thirteen ticks before that input.
-/
namespace Rule30.Two.Feedback.Five.Mux
open Recurrent Routing.Op
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm

def phase (r : Row) (k : Nat) := age (run (ref r) (11*k))
def tick (r : Row) (k : Nat) := 11*k+phase r k
def atSite (r : Row) (k : Nat) := base (k+1)+4-phase r k
def altered (k : Nat) (d : Device) (r : Row) :=
  toggle (run (seed (k+1) d r) (tick r k)) (atSite r k)

theorem bounds (r : Row) (k : Nat) :
    (tick r k=11*k+4 ∨ tick r k=11*k+5) ∧
    -↑(tick r k)≤atSite r k ∧ tick r k≤dateIn (k+1) := by
  have a : 4≤phase r k ∧ phase r k≤5 := timing _
  unfold tick atSite base Receiver.site Receiver.slack Receiver.chunks dateIn
  omega

private theorem moved (d : Device) (r : Row) (k : Nat) :
    altered k d r=fun i =>
      adjust (run (core (k+1) d r) (11*k)) (phase r k) (i-base (k+1)) := by
  funext i
  unfold altered adjust toggle seed atSite tick
  rw [translate,←run_add]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem incoming {k : Nat} {r : Row} (d : Device) (off : output r k=false) :
    let z := run (altered k d r) (dateIn (k+1)-tick r k)
    run (altered k d r) (11*k+5-tick r k) (base (k+1)-1)=true ∧
    Receiver.Ready z (dateIn (k+1)) d ∧ z (Receiver.site (dateIn (k+1)))=true := by
  have p := pre (k+1) d r
  obtain ⟨a,e⟩ := strobe p.1 p.2 (Nat.le_succ k)
  rw [show k+1-k=1 by omega] at a
  have c : Core (run (ref r) (11*k)) (-9) := (mount.ready r (-9)).hold k
  have f : data (run (ref r) (11*k)) (-9)=false := by
    have u := c.write.2.1.symm
    rw [←run_add] at u
    exact u.trans off
  obtain ⟨high,left,positive⟩ := causal a e c f
  let x := run (core (k+1) d r) (11*k)
  let v := fork x (phase r k)
  have u : 4≤phase r k ∧ phase r k≤5 := timing _
  have shift : run (altered k d r) (11*k+5-tick r k)=fun i => v (i-base (k+1)) := by
    funext i
    rw [moved,translate,show 11*k+5-tick r k=5-phase r k by unfold tick;omega]
    rfl
  have g : Receiver.focus (dateIn (k+1)) (run (altered k d r) (dateIn (k+1)-tick r k))=
      stop.turn (run v 6) := by
    funext i
    rw [Receiver.focus,show dateIn (k+1)-tick r k=11*k+5-tick r k+12 by
      unfold dateIn tick;omega,run_add,shift,translate,Routing.Op.turn,←run_add]
    change run v 12 _=run v 12 (i+6-8)
    rw [show i+Receiver.site (dateIn (k+1))-base (k+1)=i+6-8 by unfold base;omega]
  refine ⟨?_,show LeftEq _ _ by rw [g];exact left,?_⟩
  · rw [shift]
    dsimp only
    rw [show base (k+1)-1-base (k+1)= -1 by omega]
    exact high
  have z := (congrFun g 0).trans positive
  rwa [Receiver.focus,Int.zero_add] at z

theorem changed {k : Nat} {r : Row} (d : Device) (off : output r k=false) (t : Nat) :
    detector.fires (run (Receiver.board (dateIn (k+1)) d (altered k d r)) t) ↔
      tick r k+t=Receiver.date (dateIn (k+1)) d ∧ d.action 4=0 := by
  let n := dateIn (k+1)
  let m := Receiver.rounds n
  have b := bounds r k
  have l : n≤13*m := by
    have a := (Receiver.timing n).1
    unfold m Receiver.rounds
    omega
  obtain ⟨_,y,z⟩ := incoming d off
  have w := Receiver.transfer y
  rw [z] at w
  have c : Handoff.arrival m (tick r k) (altered k d r)=
      Handoff.arrival m n (run (altered k d r) (n-tick r k)) := by
    funext i
    unfold Handoff.arrival
    rw [←run_add,show n-tick r k+(13*m-n)=13*m-tick r k by unfold n at *;omega]
  have e : d.Live (Handoff.arrival m (tick r k) (altered k d r)) (Handoff.endTape m d) 4 := by
    rw [c]
    exact w
  have a := Handoff.guarded (Receiver.live (contact (k+1) d r).1)
  exact Handoff.resumed a (Nat.le_trans b.2.2 l)
    (fun i hi => if_neg (by omega : i≠atSite r k)) e t

end Rule30.Two.Feedback.Five.Mux
