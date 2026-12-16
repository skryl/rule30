import Rule30.CompassBellApertureSevenSoundPortRivetReefGuard
import Rule30.CompassBellApertureSevenSoundPortRivetReefSource

/-! A single edit four ticks before the selected pair leaves
the request field intact. It changes both tested cells and
keeps the receiver in phase for the entire patched history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef

def instant (n : Nat) := transit n+122
def before (n : Nat) := run (board n true) (instant n)
def history (n : Nat) := Meter.splice (run (board n true)) (instant n) (probe (before n) 3)

variable (n : Nat)

theorem aligned : instant n+4=13*rounds n := by
  unfold instant transit distance rounds
  omega

theorem incoming : Inlet (before n) := by
  rw [before,instant,run_add]
  exact carrying (approaching n)

theorem positivePair :
    let y:=row (board n true) (rounds n)
    (y 2,y 3,y 4)=(true,true,false) := by
  rw [row,←aligned,instant,Nat.add_assoc,run_add]
  exact operands (approaching n)

theorem difference :
    before n 3=false ∧ history n (instant n) 3=true ∧
      (∀i,i≠3 → history n (instant n) i=before n i) ∧
      Prime.packet 0 (before n)=Prime.request ∧
      Prime.packet 0 (history n (instant n))=Prime.request := by
  have e := (incoming n).data
  rw [history,Meter.splice.same]
  exact ⟨e.1,by simp [probe,Sentry.flip,Tower.trial,e.1],
    fun i g=>by rw [probe,Sentry.flip,Tower.trial,if_neg g],e.2⟩

theorem revisedPair :
    let y:=history n (13*rounds n)
    (y 2,y 3,y 4)=(false,false,true) ∧ Quiet y ∧ Steady y := by
  rw [history,←aligned,Meter.splice.right]
  have e := (incoming n).veto
  exact ⟨e.2.1,e.2.2.2⟩

theorem untouched (t : Nat) :
    Lower (history n t) 0 (8+t) ∧ ¬hit (history n t) 0 := by
  have e := aligned n
  by_cases u : t<instant n
  · rw [history,Meter.splice.left u]
    exact ((ready n true).toReady.intact (active n).1.1).1 t (by omega)
  obtain ⟨k,rfl⟩ : ∃k:Nat,t=instant n+k := ⟨t-instant n,by omega⟩
  rw [history,Meter.splice.right]
  have g := (incoming n).veto
  have p (i : Nat) : Lower (run (probe (before n) 3) i) 0 (4+i) := by
    induction i with
    | zero => exact (incoming n).edited.1
    | succ i ih => exact ih.next (g.1 i)
  exact ⟨(p k).phase (by omega),g.1 k⟩

theorem canceled (t : Nat) : Rhythm (history n t) t ∧ warn (history n t)=false := by
  have q := shape (untouched n t).1
  refine ⟨q,?_⟩
  by_cases a : t%13=0
  · by_cases u : t<instant n
    · rw [history,Meter.splice.left u]
      exact (active n).2.first _ (by have := aligned n;omega)
    obtain ⟨k,rfl⟩ : ∃k:Nat,t=13*rounds n+13*k :=
      ⟨t/13-rounds n,by have := aligned n;omega⟩
    have v := (revisedPair n).2.1 k
    rw [row,←aligned,history,Meter.splice.right,←run_add] at v
    rw [history,←aligned,Nat.add_assoc,Meter.splice.right,warn,v,Bool.and_false]
  rw [warn,q.enter,decide_eq_false a,Bool.false_and]

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
