import Rule30.WatchHeadCanalSoloTridentResult

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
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
open Trident (Turns Changes cross)

variable (f : Nat → Bool) (d a : Nat)

def edge (i : Nat) := (cross f d i,cross f d (i+1))
def different (i n : Nat) := decide (edge f d (i+a*n)≠edge f d i)
def position (i h : Nat) := i+a*TrackReturn.bisect (different f d a i) h 0
def Moved (t : Nat) := Changes f d t ∧ edge f d t≠edge f d (t+a)

theorem shift (e : Turns f d) {i h : Nat} (p0 : 0<d) (s : Changes f d i) (l : a*2^h=d) :
    i≤position f d a i h ∧ position f d a i h<i+d ∧ Moved f d a (position f d a i h) := by
  have z : different f d a i 0=false := by simp [different]
  have u : different f d a i (0+2^h)=true := by
    apply decide_eq_true
    intro r
    have b := congrArg Prod.fst r
    simp only [edge,Nat.zero_add,l,Trident.toggle f d e] at b
    cases v : cross f d i <;> rw [v] at b <;> cases b
  have y := TrackReturn.finds _ _ _ z u
  let j := TrackReturn.bisect (different f d a i) h 0
  change 0≤j ∧ j<0+2^h ∧ different f d a i j=false ∧ different f d a i (j+1)=true at y
  have p : edge f d (i+a*j)=edge f d i := by
    apply Classical.byContradiction;intro bad
    have r : different f d a i j=true := decide_eq_true bad
    rw [y.2.2.1] at r;cases r
  have b : edge f d (i+a*j+a)≠edge f d i := by
    rw [Nat.add_assoc,←Nat.mul_succ]
    exact of_decide_eq_true y.2.2.2
  have t := Nat.mul_lt_mul_of_pos_left (show j<2^h by omega)
    (show 0<a by apply Classical.byContradiction;intro bad;rw [show a=0 by omega,Nat.zero_mul] at l;omega)
  have x : Changes f d (i+a*j) := by
    have g := Prod.mk.inj p
    rw [Changes,g.1,g.2]
    exact s
  change i≤i+a*j ∧ i+a*j<i+d ∧ Moved f d a (i+a*j)
  exact ⟨by omega,by omega,x,by rw [p];exact Ne.symm b⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
