import Rule30.WatchHeadCanalSoloTandemNeighbor

import Rule30.TrackReturnSearch

/-! Find a spatial pair by a single bisection over one half-period.
The number of calls to the raw waveform is linear in the rank plus
the binary log of the base period. -/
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

def stripe (f : Nat → Bool) (c : Bool) (i : Nat) :=
  (f i ^^ f 0) ^^ ((!c) && decide (i%2=1))

def pick (f : Nat → Bool) (c : Bool) (d : Nat) := TrackReturn.bisect (stripe f c) d 0

theorem changes (f : Nat → Bool) (c : Bool) (d : Nat) (e : 0<d) (a : f (2^d)=(!f 0)) :
    let i := pick f c d
    i<2^d ∧ (f i ^^ f (i+1))=c := by
  have v : 2^d%2≠1 := by
    have u := Nat.pow_dvd_pow 2 e
    rw [Nat.pow_one] at u;omega
  have z : stripe f c 0=false := by simp [stripe]
  have t : stripe f c (0+2^d)=true := by
    simp [stripe,a,v]
  have y := TrackReturn.finds _ d _ z t
  let i := pick f c d
  change 0≤i ∧ i<0+2^d ∧ stripe f c i=false ∧ stripe f c (i+1)=true at y
  refine ⟨by omega,?_⟩
  have g : decide ((i+1)%2=1)=(!decide (i%2=1)) := by
    by_cases r : i%2=1
    · rw [decide_eq_true r,decide_eq_false (show (i+1)%2≠1 by omega)];rfl
    rw [decide_eq_false r,decide_eq_true (show (i+1)%2=1 by omega)];rfl
  have law : ∀a b u c p : Bool, ((a ^^ u) ^^ ((!c) && p))=false →
      ((b ^^ u) ^^ ((!c) && !p))=true → (a ^^ b)=c := by decide +kernel
  have r := y.2.2
  rw [stripe,stripe,g] at r
  exact law _ _ _ _ _ r.1 r.2

variable (q : Clock) (k L d : Nat) (c : Bool)

def moment := L+pick (fun i => Triple.ray q k (L+i)) c d
def next := let i := moment q k L d c
  if east q k i=c then i else i+1

theorem recover (e : q.P*2^k=2^d) (p : 0<d) :
    L≤next q k L d c ∧ next q k L d c≤L+2^d ∧ east q k (next q k L d c)=c := by
  let f (i : Nat) := Triple.ray q k (L+i)
  have h : f (2^d)=(!f 0) := by unfold f;rw [←e,Triple.flip,Nat.add_zero]
  have b := changes f c d p h
  let t := moment q k L d c
  have lower : L≤t := Nat.le_add_right _ _
  have upper : t<L+2^d := Nat.add_lt_add_left b.1 L
  have x : (Triple.ray q k t ^^ Triple.ray q k (t+1))=c := by
    unfold t moment;rw [Nat.add_assoc];exact b.2
  have g := pairing q k t
  change L≤(if east q k t=c then t else t+1) ∧
    (if east q k t=c then t else t+1)≤L+2^d ∧ east q k (if east q k t=c then t else t+1)=c
  split
  · exact ⟨lower,by omega,by assumption⟩
  next f =>
    rw [g.1] at x
    refine ⟨by omega,by omega,?_⟩
    rw [g.2]
    have y : ∀a b d u v : Bool, (a ^^ localRule a b d)=v → b≠v →
        localRule b d u=v := by decide +kernel
    exact y _ _ _ _ _ x f

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
