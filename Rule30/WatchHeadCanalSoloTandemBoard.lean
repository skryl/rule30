import Rule30.WatchHeadCanalSoloTandemRack

/-! Two visits at the same genuine source command occur on every
installation. Only one is attached to the physical receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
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
open Fast (Clock)
open TrackBeacon (Word queue tip)
open Triple (ray flip adjacent)
open TrackSingleton (age rank place scale unit adjust pointer goal elapsed tick epoch)
open TrackSync (Good payload index words size)
set_option maxHeartbeats 350000
open Gate (entry port)

namespace Adapter
variable (q : Clock) (r t n : Nat) (e : q.P=2^96)
variable {b c : Bool}

theorem remote (i : Int) (l : entry t n+↑rack.d≤i) :
    (board q r t n e).x i=q.x (i-↑rack.d-entry t n+q.tap r) := by
  change rack.board t n (Landing.board q r t n) i=_
  rw [rack.upper _ _ _ _ l,Landing.board,Gate.upper _ _ _ _ (by omega),Landing.source]

theorem before (s : Nat) (l : s<t) : run (board q r t n e).x s 0=beatAt 0 s 0 := by
  have p := (Retry.space t n).1
  rw [beatAt,←Steer.run_wall]
  exact light_cone (fun i _ _ => rack.lower t n (placed q r t n e).x i (by omega))

theorem signal (h : both q r t b c) : Alarm (board q r t n e).x ↔ b=false := by
  have u := prepared q r t n e h
  have l := (Retry.space t n).2.1
  cases b
  · exact ⟨fun _ => rfl,fun _ => Retry.later ((station u l).2 rfl)⟩
  exact ⟨fun v => False.elim (Armed.quiet
    (rack.whole t n (placed q r t n e).x (silent u l)) v),fun v => Bool.noConfusion v⟩

theorem limits (a : Int) (f : ∀i≥a,q.x i=false) :
    let x := (board q r t n e).x
    (∀i<Gate.bound t n,x i=Steer.wall 0 i) ∧ ∃y,∀i≥y,x i=false := by
  refine ⟨rack.lower t n (placed q r t n e).x,?_⟩
  refine ⟨max (entry t n+↑rack.d) (a+↑rack.d+entry t n-q.tap r),?_⟩
  intro i l
  rw [remote _ _ _ _ _ i (by omega)]
  exact f _ (by omega)

end Adapter

namespace Selected

def clock := TrackSingleton.base TrackSync.payload
def live (w : Word) := TrackSingleton.sender clock w
def position (h : Nat) := TrackSingleton.rank (TrackSync.index h)
def atTime (h : Nat) (w : Word) (c : Bool) :=
  date clock (TrackSync.index h) TrackSync.payload w c
theorem speed : clock.P=2^96 := TrackReturn.period
theorem power (w : Word) : (live w).P=2^96 := speed

def device (h : Nat) (w : Word) (c : Bool) (n : Nat) :=
  Adapter.board (live w) (position h) (atTime h w c) n (power w)

variable (h : Nat) (w : Word) (c : Bool) (n : Nat)

theorem retained :
    TrackSingleton.equipped clock TrackSync.payload w (device h w c n) := by
  have a := TrackSingleton.literal TrackSync.payload w
  exact ⟨a.1,Adapter.header _ _ _ _ _ a.2⟩

theorem every (j : Nat) (e : TrackBeacon.queue TrackSync.payload w j≠[]) :
    let q := device h w c n
    let x := q.row (TrackSingleton.elapsed clock TrackSync.payload w j)
    let s := TrackSingleton.wait clock j q (Fast.shape TrackSync.table)
      (TrackBeacon.queue TrackSync.payload w j).length x
    0<s ∧ TrackSingleton.elapsed clock TrackSync.payload w j+s=
      TrackSingleton.elapsed clock TrackSync.payload w (j+1) :=
  TrackSingleton.prior _ _ _ _ _ (retained h w c n).1 (retained h w c n).2 e

theorem borders :
    let x := (device h w c n).x
    (∀i<Gate.bound (atTime h w c) n,x i=Steer.wall 0 i) ∧
    ∃a,∀i≥a,x i=false :=
  Adapter.limits (live w) (position h) (atTime h w c) n (power w)
    (↑(TrackSingleton.raw TrackSync.payload).length+2)
    (TrackSingleton.outside TrackSync.payload w).2

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
