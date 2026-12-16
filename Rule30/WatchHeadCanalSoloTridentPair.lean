import Rule30.WatchHeadCanalSoloTridentWave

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

def leading (m : Nat) := decide (2≤m)
def trailing (p : Bool) (m : Nat) := p ^^ decide (m=1 ∨ m=2)

variable (f : Nat → Bool) (D' : Nat)

theorem pairs (e : Turns f D') {i : Nat} (r : Ready f D' i) (m : Nat) (a : m≤3) :
    f (i+D'*m)=leading m ∧ f (i+D'*m+1)=trailing (f (i+1)) m := by
  obtain ⟨x,y,d⟩ := r
  simp only [Changes,cross,x,y,Nat.add_right_comm i 1 D'] at d
  have z : f (i+D'+1)=(!f (i+1)) := by
    cases c : f (i+1) <;> cases u : f (i+D'+1) <;> simp_all
  have n := e (i+1)
  have h := e (i+D'+1)
  rw [show i+1+D'+D'=i+D'+D'+1 by omega] at n
  rw [show i+D'+1+D'+D'=i+D'+D'+D'+1 by omega,z] at h
  rcases show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega with rfl|rfl|rfl|rfl
  · simp [x,leading,trailing]
  · simp [y,z,leading,trailing]
  · rw [show i+D'*2=i+D'+D' by omega,e,x,n]
    simp [leading,trailing]
  rw [show i+D'*3=i+D'+D'+D' by omega,e,y,h]
  simp [leading,trailing]

def selector (p : Bool) (m : Nat) :=
  2*(leading m).toNat+(trailing p m).toNat

theorem distinct (p : Bool) (m n : Nat) (l : m≤3) (u : n≤3) :
    selector p m=selector p n ↔ m=n := by
  have a : ∀b,∀i j : Fin 4,selector b i.val=selector b j.val ↔ i.val=j.val :=
    by decide +kernel
  exact a p ⟨m,by omega⟩ ⟨n,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
