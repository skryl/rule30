import Rule30.BobbinReachGuard

/-! For the 11 trajectory, birth is the final tick at which the moving rank-four cell can change 01. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reach
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {x y : Row} {c : Clock} {u w : Word} {b d : Int} {i j k m n p r s t : Nat}

def original := run (Pin.row true true)
def fence := Pin.hub+32

theorem installed : Shield (original Pin.trigger) Pin.hub := by
  have e := Pin.mounted (run (Pin.row true true) Pin.gate)
    (by rw [Pin.physical];exact (Pin.assembled _ _).1)
  rw [←run_add] at e
  exact Shield.high e.1 (e.2.trans (Pin.operands true true).2.2)

theorem perpetual (l : Pin.trigger≤t) : Shield (original t) Pin.hub := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction k with
  | zero => exact installed
  | succ k ih => exact ih.stays

theorem same {z : Row} (l : Pin.gate<t) (e : ∀ j≤fence,z j=original t j) :
    ∀ n,¬Watched.alarm.fires (run z n) := by
  have a : Shield (step z) Pin.hub := by
    apply Shield.arbitrary (x:=original (t+1))
    · exact perpetual (by unfold Pin.trigger;omega)
    intro i b
    change step z i=step (original t) i
    rw [step,step,e _ (by unfold fence;omega),e _ (by unfold fence;omega),e _ (by unfold fence;omega)]
  intro n
  cases n with
  | zero =>
    have p : ¬Watched.alarm.fires (original t) := (Pin.ordinary true true).2 rfl _
    rw [atZero,hit] at p
    rw [run,atZero,hit,e _ (by decide : 0≤fence),e _ (by decide : (0:Int)+1≤fence)]
    exact p
  | succ n =>
    rw [show n+1=1+n by omega,run_add,atZero,
      show (0:Int)=Pin.hub-41*↑Pin.count by unfold Pin.hub;omega]
    exact a.forever Pin.count n

theorem after (l : Pin.gate<t) (n : Nat) :
    ¬Watched.alarm.fires (QueueVeto.Frontier.Trace.edit (Pin.row true true)
      t (Pin.point t Pin.pin) n) := by
  rw [QueueVeto.Frontier.Trace.edit]
  split
  · exact (Pin.ordinary true true).2 rfl _
  have b : fence<Pin.point t Pin.pin := by
    unfold fence Pin.hub Pin.point Pin.base Pin.port Pin.trigger
    rw [show Pin.pin=(-9) by decide,show Pin.level=(-10) by decide]
    omega
  exact same l (fun _ h => CyclicScan.Duet.change.other _ _ _ (by omega)) _

theorem last (l : Pin.gate≤t) :
    (∃ n,Watched.alarm.fires (QueueVeto.Frontier.Trace.edit (Pin.row true true)
      t (Pin.point t Pin.pin) n)) ↔ t=Pin.gate := by
  constructor
  · rintro ⟨n,h⟩
    rcases Nat.eq_or_lt_of_le l with f|f
    · exact f.symm
    exact False.elim (after f n h)
  rintro rfl
  exact ⟨_,((Pin.veto true true).1 rfl).1⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Reach
