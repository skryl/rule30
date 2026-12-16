import Rule30.WatchHeadCanalSoloTridentSample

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

def mask (p : Bool) (v : Fin 8) :=
  (v.val.testBit (if p then 1 else 0)).toNat +
  2*(v.val.testBit (if p then 0 else 1)).toNat + 12*(v.val.testBit 2).toNat
def lookup (p : Bool) (v : Fin 8) := Triple.expand (mask p v)

theorem valid : ∀p v,Triple.allowed false (lookup p v)=true := by decide +kernel

theorem table (p : Bool) (v : Fin 8) (m : Nat) (h : m≤2) :
    (mask p v).testBit (selector p m)=v.val.testBit m := by
  have r : ∀a b,∀n : Fin 3,(mask a b).testBit (selector a n.val)=b.val.testBit n.val :=
    by decide +kernel
  exact r p v ⟨m,by omega⟩

theorem haltOnly : ∀p,mask p 4=12 := by decide +kernel

def rack (p : Bool) (v : Fin 8) := Triple.mount false (lookup p v)

theorem reacts (p : Bool) (v : Fin 8) (x : Row) (t n : Nat) :
    Alarm ((rack p v).board t n x) ↔
    (mask p v).testBit (Triple.pairIndex (run x t) (Gate.port t n))=true := by
  rw [rack,lookup,Triple.mounted (Triple.compact _) (valid p v) x t n,Triple.view]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
