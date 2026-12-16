import Rule30.WatchHeadCanalSoloTandemGate

/-! Leave the whole selected speed-one half-plane undisturbed
while connecting the two adjacent sites to a fixed receiver. -/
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

def placed (e : q.P=2^96) := Landing.clock q r t n 96 e

theorem address : (placed q r t n e).tap r=entry t n := Landing.address ..

theorem room : entry t n≤(placed q r t n e).d := by
  rw [←address q r t n e]
  unfold Clock.tap;omega

def board (e : q.P=2^96) :=
  rack.clock (placed q r t n e) t n (room q r t n e) 96 e

theorem header {p : CTS.Program} (h : q.Loaded p) : (board q r t n e).Loaded p :=
  rack.loaded _ _ _ _ _ _ (Landing.loaded q r t n 96 e h)

theorem location : (board q r t n e).tap r=entry t n+↑rack.d := by
  rw [board,rack.tap _ _ _ _ _ _ (by rw [address];omega),address]

theorem same (s : Nat) (i : Int) (l : 0≤i) :
    let c := board q r t n e
    Ruler.frame c.x s (c.tap r+i)=Ruler.frame q.x s (q.tap r+i) := by
  dsimp only
  rw [location]
  change Ruler.frame (rack.board t n (placed q r t n e).x) s _=_
  rw [rack.aligned _ _ _ _ _ (by omega)]
  change Ruler.frame (Landing.board q r t n) s _=_
  rw [Landing.same _ _ _ _ _ _ (by omega)]
  congr 1;omega

theorem bothKeep {s : Nat} {b c : Bool} (h : both q r s b c) : both (board q r t n e) r s b c := by
  have z := same q r t n e s 0 (by decide)
  simp only [Int.add_zero] at z
  rw [both,Triple.ray,east,z,same q r t n e s 1 (by decide)]
  exact h

theorem point : (board q r t n e).tap r+↑t=Retry.start t n+78 := by
  rw [location,show rack.d=57 by rfl,entry,Retry.start]
  omega

theorem prepared {b c : Bool} (h : both q r t b c) :
    contact (run (board q r t n e).x t) (Retry.start t n) b c := by
  have v : run (placed q r t n e).x t (port t n)=b := by
    rw [show port t n=entry t n+↑t by unfold entry;omega]
    change Ruler.frame (Landing.board q r t n) t (entry t n)=b
    rw [Landing.same _ _ _ _ _ _ (by omega),Int.sub_self,Int.zero_add]
    exact h.1
  have y : Prefix (run (board q r t n e).x t) (Retry.start t n) 79 (rack.word b) := by
    rw [←v];exact rack.pad t n _
  have a := (bothKeep q r t n e h).2
  rw [east,Ruler.frame,Int.add_right_comm,point] at a
  refine ⟨y.west,y.packet.append (m:=1) ?_⟩
  intro i l
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,
    show Retry.start t n+↑(79:Nat)=Retry.start t n+78+1 by omega,a]
  cases c <;> decide

end Adapter
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
