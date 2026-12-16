import Rule30.WatchHeadCanalSoloTandemResult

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

variable (f : Nat → Bool) (D' : Nat)

def Turns := ∀t,f (t+D'+D')=(!f t)
def cross (i : Nat) := f i ^^ f (i+D')
def Changes (i : Nat) := cross f D' i≠cross f D' (i+1)

theorem toggle (e : Turns f D') (i : Nat) :
    cross f D' (i+D')=(!cross f D' i) := by
  rw [cross,cross,e]
  cases f i <;> cases f (i+D') <;> rfl

theorem liftChange (e : Turns f D') {i : Nat}
    (s : Changes f D' i) : Changes f D' (i+D') := by
  rw [Changes,Nat.add_right_comm i D' 1,toggle f D' e,toggle f D' e]
  simpa using s

def seek (L d : Nat) :=
  L+TrackReturn.bisect (fun i => cross f D' (L+i) ^^ cross f D' L) d 0

theorem crossing (e : Turns f D') (L d : Nat) (s : D'=2^d) :
    L≤seek f D' L d ∧ seek f D' L d<L+D' ∧ Changes f D' (seek f D' L d) := by
  let g (i : Nat) := cross f D' (L+i) ^^ cross f D' L
  have z : g 0=false := by simp [g]
  have t : g (0+2^d)=true := by simp [g,←s,toggle f D' e]
  have y := TrackReturn.finds g d _ z t
  let i := TrackReturn.bisect g d 0
  change 0≤i ∧ i<0+2^d ∧ g i=false ∧ g (i+1)=true at y
  change L≤L+i ∧ L+i<L+D' ∧ Changes f D' (L+i)
  refine ⟨by omega,by omega,?_⟩
  intro a
  have b : g i=g (i+1) := by unfold g;rw [a,Nat.add_assoc]
  rw [y.2.2.1,y.2.2.2] at b
  contradiction

def align (i : Nat) :=
  if f i then (if f (i+D') then i+D'+D' else i+D')
  else if f (i+D') then i+D'+D'+D' else i

def Ready (i : Nat) := f i=false ∧ f (i+D')=false ∧ Changes f D' i

theorem aligned (e : Turns f D') {i : Nat} (s : Changes f D' i) :
    i≤align f D' i ∧ align f D' i≤i+3*D' ∧ Ready f D' (align f D' i) := by
  have a := liftChange f D' e s
  have b := liftChange f D' e a
  have c := liftChange f D' e b
  unfold Turns at e
  cases u : f i <;> cases v : f (i+D') <;>
    simp only [align,u,v,Bool.false_eq_true,if_false,if_true,Ready,e,Bool.not_true,
      Bool.not_false,true_and,s,a,b,c,and_true] <;> omega

def phase (L d : Nat) := align f D' (seek f D' L d)

theorem calibrated (e : Turns f D') (L d : Nat) (s : D'=2^d) :
    L≤phase f D' L d ∧ phase f D' L d<L+4*D' ∧ Ready f D' (phase f D' L d) := by
  obtain ⟨l,h,r⟩ := crossing f D' e L d s
  obtain ⟨a,b,u⟩ := aligned f D' e r
  unfold phase
  exact ⟨by omega,by omega,u⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
