import Rule30.WatchHeadCanalSoloChoiceResult

import Rule30.TrackSyncResult

/-! A speed-one tap of rank at least one supplies all four spatial
pairs, not only all four temporal pairs. -/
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

def east (q : Clock) (k t : Nat) := Ruler.frame q.x t (q.tap k+1)
def both (q : Clock) (k t : Nat) (b c : Bool) :=
  Triple.ray q k t=b ∧ east q k t=c

variable (q : Clock) (k L : Nat)

theorem repeatEast (t : Nat) :
    east q k (t+q.P*2^k)=east q k t := by
  rw [east,east,Nat.add_comm,Ruler.add]
  exact (Ruler.front (q.change k) t).2 _ (by omega)

theorem pairing (t : Nat) :
    Triple.ray q k (t+1)=localRule (Triple.ray q k t) (east q k t) (Ruler.frame q.x t (q.tap k+2)) ∧
    east q k (t+1)=localRule (east q k t) (Ruler.frame q.x t (q.tap k+2))
      (Ruler.frame q.x t (q.tap k+3)) := by
  unfold Triple.ray east
  rw [Ruler.add]
  simp only [Ruler.frame,run,Rule30.step]
  constructor <;> congr 2 <;> omega

theorem neighbor (c : Bool) :
    ∃t,L≤t ∧ t≤L+3*(q.P*2^(k+1)) ∧ both q (k+1) t true c := by
  obtain ⟨t,l,u,a,b⟩ := adjacent q k L true (!c)
  obtain ⟨p,r⟩ := pairing q (k+1) t
  rw [a,b,localRule] at p
  by_cases e : east q (k+1) t=c
  · exact ⟨t,l,by omega,a,e⟩
  have z : c=true ∧ east q (k+1) t=false ∧ east q (k+1) (t+1)=true := by
    rw [r]
    generalize east q (k+1) t=v at *
    generalize Ruler.frame q.x t (q.tap (k+1)+2)=w at *
    cases c <;> cases v <;> cases w <;> simp_all [localRule]
  rw [z.1] at b ⊢
  exact ⟨t+1+q.P*2^(k+1),by omega,by omega,
    by rw [Triple.flip,b];rfl,by rw [repeatEast,z.2.2]⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
