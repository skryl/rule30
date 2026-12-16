import Rule30.WatchHeadCanalSoloChoiceAlarm

/-! Only the first 71 cells are prepared. The actual physical tag
contact and the whole suffix to its east are preserved. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Choice
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
open Edge (endWidth roll_first)
open Triple (validStep nextStep)
open Retry (Ready slot)
set_option maxHeartbeats 250000

def rack : Edge.Rack := ⟨50,seed⟩

namespace Selected
open Fast (Clock)
open TrackBeacon (Word queue)
open Gate (entry port)
open Retry.Selected (T J value)
variable (P w : Word) (k n : Nat)

def sender := Edge.Selected.device P w k n rack

theorem packet : Prefix (run (sender P w k n).x (T P w k)) (J P w k n)
    72 (input (value P w k n)) := Edge.Selected.placed P w k n rack

theorem source (i : Nat) :
    let q := TrackSingleton.sender (TrackSingleton.base P) w
    let t := T P w k
    run (sender P w k n).x t (J P w k n+71+↑i) =
      run q.x t (q.tap (TrackSingleton.rank k)+↑t+↑i) := by
  dsimp only
  let t := T P w k
  let q := TrackSingleton.sender (TrackSingleton.base P) w
  change run (rack.board t n (Landing.board q (TrackSingleton.rank k) t n)) t
    (Retry.start t n+71+↑i)=_
  rw [Edge.Rack.rays _ _ _ _ _ _ (by rw [show rack.d=50 by rfl];unfold entry Retry.start;omega),
    show Retry.start t n+71+↑i-↑rack.d=port t n+↑i by
      rw [show rack.d=50 by rfl];unfold Retry.start;omega,
    Landing.board,Gate.rays _ _ _ _ _ (by unfold entry;omega),Landing.translated]
  congr 1;unfold entry;dsimp [q,t];omega

theorem admitted : Alarm (sender P w k n).x ↔
    TrackSingleton.contact (TrackSingleton.base P) k (queue P w k)=false := by
  rw [←Retry.Selected.physical P w k n]
  have a := packet P w k n
  have l : 137≤J P w k n := (Retry.space (T P w k) n).2.1
  constructor
  · intro u
    cases e : value P w k n
    · rfl
    rw [e] at a
    exact False.elim (Armed.quiet
      (rack.whole (T P w k) n (TrackSingleton.mount P w k n).x (silent a l)) u)
  exact fun e => Retry.later ((station a l).2 e)

theorem timing :
    let x := (sender P w k n).x
    let t := T P w k
    let j := J P w k n
    Retry.Ready (run x (t+55)) (j+5) false ∧
    run x (t+55) (j+43)=value P w k n ∧
    (Alarm x ↔ run x (t+55) (j+43)=false) ∧
    (value P w k n=true → Present (run x (t+77)) (j+7) true) ∧
    (value P w k n=false →
      Retry.Ready (run x (t+77)) (j+7) (run x (t+55) (j+48)) ∧
      (run x (t+55) (j+48)=false → Retry.Ready (run x (t+99)) (j+9) true)) := by
  dsimp only
  rw [run_add,run_add,run_add]
  have a := packet P w k n
  obtain ⟨_,f,g,_⟩ := generated a
  refine ⟨f,g,?_,?_,?_⟩
  · rw [g,admitted,Retry.Selected.physical]
  · intro e;rw [e] at a;exact lock a
  intro e;rw [e] at a;exact decision a

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
theorem family {m : Nat} (p : Weave.Counter.Program (Fin m)) (s : Two.Config (Fin m)) (n : Nat) :
    (∃k,Alarm (sender Twin.Fixed.P (TrackSingleton.input p s) k n).x) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  rw [←TrackSingleton.family p s n]
  exact exists_congr (fun k => (admitted _ _ k n).trans (TrackSingleton.mountSite _ _ k n).symm)

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Choice
