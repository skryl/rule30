import Rule30.WatchHeadCanalSoloExactOrient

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

def polarity (i : Nat) := !f (i+1)
def pair (i : Nat) := 2*(f i).toNat+(f (i+1)).toNat
def Signal (i w : Nat) := (Trident.mask (polarity f i) 1).testBit (pair f (i+w))=true

theorem signal (i w : Nat) :
    Signal f i w ↔ f (i+w)=false ∧ f (i+w+1)=(!f (i+1)) := by
  have z : ∀x y b : Bool,
      (Trident.mask (!b) 1).testBit (2*x.toNat+y.toNat)=true ↔ x=false ∧ y=(!b) :=
    by decide +kernel
  exact z _ _ _

theorem suppress {i w : Nat} (x : f i=true) (s : Avoid f i w) : ¬Signal f i w := by
  rw [signal]
  intro h
  rcases s with u|u
  · rw [x,h.1] at u;cases u
  rw [h.2] at u
  cases y : f (i+1) <;> rw [y] at u <;> cases u

theorem isolate (e : Turns f d) {i : Nat} (h : Ready f d a i) :
    ¬Signal f i 0 ∧ ¬Signal f i d ∧ ¬Signal f i a ∧ Signal f i (d*2) := by
  refine ⟨suppress _ h.1 (Or.inl rfl),suppress _ h.1 h.2.1,suppress _ h.1 h.2.2,?_⟩
  rw [signal,show i+d*2+1=i+1+d+d by omega,show i+d*2=i+d+d by omega,e,e,h.1]
  exact ⟨rfl,rfl⟩

theorem ordinary (e : Turns f d) {i : Nat} (h : Ready f d a i) (m : Nat) (l : m≤2) :
    Signal f i (d*m) ↔ m=2 := by
  have v := isolate _ _ _ e h
  rcases show m=0 ∨ m=1 ∨ m=2 by omega with rfl|rfl|rfl
  · rw [Nat.mul_zero];exact iff_of_false v.1 (by decide)
  · rw [Nat.mul_one];exact iff_of_false v.2.1 (by decide)
  exact iff_of_true v.2.2.2 rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
