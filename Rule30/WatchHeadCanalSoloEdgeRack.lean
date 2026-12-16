import Rule30.WatchHeadCanalSoloEdgeEdit

/-! Put a strip against an existing moving ray at a selected time.
Only the part strictly west of the selected source is prepared. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll socket bridge Waiting Miss Returns visit)
open Packet (agree)
open Gate (entry port)
open Retry (space)

structure Rack where
  d : Nat
  w : Nat

namespace Rack

variable (a : Rack)

def word (b : Bool) := join 1 (21+a.d) a.w b.toNat
def shift (x : Row) : Row := fun i => x (i-↑a.d)
def dock (t n : Nat) (x : Row) : Row := fun i =>
  if i<Retry.start t n then Steer.wall (Retry.start t n) i
  else if i<port t n+↑a.d then a.w.testBit (i-Retry.start t n).toNat else x i
def board (t n : Nat) (x : Row) :=
  Steer.Back.repair (a.shift x) t (port t n+↑a.d-1) (a.dock t n (run (a.shift x) t))

variable (t n : Nat) (x : Row)

theorem translate (r : Nat) (i : Int) : run (a.shift x) r i=run x r (i-↑a.d) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

private theorem matching :
    ∀i>port t n+↑a.d-1,a.dock t n (run (a.shift x) t) i=run (a.shift x) t i := by
  intro i hi
  rw [dock,if_neg (by unfold Retry.start;omega),if_neg (by omega)]

theorem restore : run (a.board t n x) t=a.dock t n (run (a.shift x) t) :=
  (Steer.Back.restore (a.matching t n x)).1

theorem upper (i : Int) (h : entry t n+↑a.d≤i) : a.board t n x i=x (i-↑a.d) :=
  (Steer.Back.restore (a.matching t n x)).2 0 (by omega) i (by unfold entry at h;omega)

theorem lower (i : Int) (h : i<Gate.bound t n) : a.board t n x i=Steer.wall 0 i := by
  have g := Steer.Back.lower (s:=Retry.start t n) (l:=Retry.start t n)
    (a.matching t n x) (fun j hj => if_pos hj) i (by unfold Retry.start;unfold Gate.bound at h;omega)
  have q := (space t n).2.2
  rw [board,g]
  unfold Steer.wall Steer.base;congr 2;omega

theorem rays (r : Nat) (i : Int) (l : entry t n+↑a.d+↑r≤i) :
    run (a.board t n x) r i=run x r (i-↑a.d) := by
  rw [←translate]
  exact light_cone (fun j lo _ => a.upper t n x j (by omega))

theorem pad : Prefix (run (a.board t n x) t) (Retry.start t n) (21+a.d+1)
      (a.word (run x t (port t n))) := by
  rw [restore]
  refine ⟨fun _ hi => if_pos hi,?_⟩
  apply Packet.Has.append (n:=21+a.d) (m:=1)
  · intro i hi
    rw [dock,if_neg (by omega),if_pos (by unfold Retry.start;omega),
      show (Retry.start t n+↑i-Retry.start t n).toNat=i by omega]
  intro i hi
  rw [show i=0 by omega,dock,if_neg (by omega),if_neg (by unfold Retry.start;omega),
    translate,show Retry.start t n+↑(21+a.d)+↑(0:Nat)-↑a.d=port t n by unfold Retry.start;omega]
  cases run x t (port t n) <;> decide

theorem whole (h : Quiet (run (a.board t n x) t) (Retry.start t n)) :
    Quiet (a.board t n x) 0 := by
  intro r
  by_cases c : r<t
  · have g := (space t n).1
    rw [beatAt,←Steer.run_wall]
    exact light_cone (fun i _ _ => a.lower t n x i (by omega))
  have q := h (r-t)
  rw [←run_add,show t+(r-t)=r by omega] at q
  have w := (space t n).2.2
  rw [q]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

end Rack

def outer : Rack :=
  ⟨321,0x1a581adf6428f6a9bad765d56cea5af7613e79a3a2cc158b641cec084df9bd2e042ff139c3f7ff2a9c7f2a⟩
def inner : Rack := ⟨131,0x639cc20a9955792e042ff139c3f7ff2a9c7f2a⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
