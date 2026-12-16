import Rule30.QueueVetoWindowVeto

/-! Summary. This is a live, restricted Siren family. The receiver
uses a single width-scheduled window and an independent train of
literal copies of the input. No general source detector follows. -/
namespace Rule30.QueueVeto.Window
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
open Parity (total odd bit)
set_option maxRecDepth 8192
open Watched (alarm)
open Repetition (Failed)

theorem variation {v w : Word} (h : v.length=w.length) (g : tick v=tick w) : v=w :=
  distinct h (Nat.eq_of_mul_eq_mul_left speed g)

theorem decisionCell (w : Word) (k : Nat) :
    let j := index w.length
    let x := frame (line w k) (tick w)
    let c := clock w k
    c.tap (j+1)=pin w k ∧ x (pin w k)=parity w ∧
    (∀ i v,parse c (Queue.Fast.raw program).length x i v=true ↔ j=i ∧ v=tape w) ∧
    ∃ u,tape w=(!parity w)::u := by
  exact ⟨tap_eq w k _,head w k,
    fun i v => by rw [←launch,unique,(front w).1],(front w).2.2⟩

theorem interval (w : Word) (k : Nat) (l : k≤size w.length) :
    let n := w.length
    commandAt w (index n)=tick w ∧
    tick w<opening n k ∧ opening n k<visit w k ∧ visit w k<trigger n k ∧
    (Halts CTS.next tag.marked (start w) → trigger n k+72<commandAt w (index n+1)) := by
  dsimp only
  refine ⟨launch w,follow w k,?_,?_,fun h => inTime w k ((marked w).mp h) l⟩
  · have := (bounds w k).1
    unfold visit opening;omega
  have := (timing w k).1
  unfold trigger;omega

theorem window (w : Word) (k : Nat) :
    let yes := Halts CTS.next tag.marked (start w)
    let event := alarm.eventually (row w k)
    (event ↔ yes) ∧ (event ↔ ∃i,Siren.Burst (current w i).tape) ∧
    (Failed (run (row w k)) 0 ↔ yes) ∧
    (yes → Watched.Control.First (row w k) (due w.length k)) ∧
    (¬yes → ∀ t,¬alarm.fires (run (row w k) t)) ∧
    (∀ t,¬alarm.fires (veto w k t)) := by
  refine ⟨decision w k,siren w k,heartbeat w k,fun a => report w k ((marked w).mp a),
    fun g => never w k ?_,suppressed w k⟩
  cases a : parity w
  · exact False.elim (g ((marked w).mpr a))
  rfl

end Rule30.QueueVeto.Window
