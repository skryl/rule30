import Rule30.WatchHeadCanalSoloTridentTable

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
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
open TrackSingleton (age rank place scale unit adjust pointer goal elapsed tick epoch)
set_option maxHeartbeats 350000
open Gate (entry port)

namespace Adapter

variable {o : Nat} (q : Clock) (r t n : Nat) (e : q.P=2^o)

def placed (e : q.P=2^o) := Landing.clock q r t n o e

theorem address : (placed q r t n e).tap r=entry t n := Landing.address ..

theorem room : entry t n≤(placed q r t n e).d := by
  rw [←address q r t n e]
  unfold Clock.tap;omega

variable (a : Edge.Rack)

def board :=
  a.clock (placed q r t n e) t n (room q r t n e) o e

theorem header {p : CTS.Program} (h : q.Loaded p) : (board q r t n e a).Loaded p :=
  a.loaded _ _ _ _ _ _ (Landing.loaded q r t n o e h)

theorem location : (board q r t n e a).tap r=entry t n+↑a.d := by
  rw [board,a.tap _ _ _ _ _ _ (by rw [address];omega),address]

theorem same (s : Nat) (i : Int) (l : 0≤i) :
    let c := board q r t n e a
    Ruler.frame c.x s (c.tap r+i)=Ruler.frame q.x s (q.tap r+i) := by
  dsimp only
  rw [location]
  change Ruler.frame (a.board t n (placed q r t n e).x) s _=_
  rw [a.aligned _ _ _ _ _ (by omega)]
  change Ruler.frame (Landing.board q r t n) s _=_
  rw [Landing.same _ _ _ _ _ _ (by omega)]
  congr 1;omega

theorem remote (i : Int) (l : entry t n+↑a.d≤i) :
    (board q r t n e a).x i=q.x (i-↑a.d-entry t n+q.tap r) := by
  change a.board t n (Landing.board q r t n) i=_
  rw [a.upper _ _ _ _ l,Landing.board,Gate.upper _ _ _ _ (by omega),Landing.source]

theorem before (s : Nat) (l : s<t) : run (board q r t n e a).x s 0=beatAt 0 s 0 := by
  have p := (Retry.space t n).1
  rw [beatAt,←Steer.run_wall]
  exact light_cone (fun i _ _ => a.lower t n (placed q r t n e).x i (by omega))

theorem limits (b : Int) (f : ∀i≥b,q.x i=false) :
    let x := (board q r t n e a).x
    (∀i<Gate.bound t n,x i=Steer.wall 0 i) ∧ ∃y,∀i≥y,x i=false := by
  refine ⟨a.lower t n (placed q r t n e).x,?_⟩
  refine ⟨max (entry t n+↑a.d) (b+↑a.d+entry t n-q.tap r),?_⟩
  intro i l
  rw [remote _ _ _ _ _ _ i (by omega)]
  exact f _ (by omega)


theorem preserves (s : Nat) : Triple.ray (board q r t n e a) r s=Triple.ray q r s := by
  have z := same q r t n e a s 0 (by decide)
  simp only [Int.add_zero] at z
  exact z

theorem signal (p : Bool) (v : Fin 8) : Alarm (board q r t n e (rack p v)).x ↔
    (mask p v).testBit (Triple.timed q r t)=true := by
  change Alarm ((rack p v).board t n (placed q r t n e).x) ↔ _
  rw [reacts,show port t n=(placed q r t n e).tap r+↑t by rw [address,entry];omega,
    Triple.readPair,Triple.timed,Triple.timed]
  have z (s : Nat) : Triple.ray (placed q r t n e) r s=Triple.ray q r s :=
    Landing.sampled q r t n o e (Nat.le_refl r) s
  rw [z,z]

end Adapter
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
