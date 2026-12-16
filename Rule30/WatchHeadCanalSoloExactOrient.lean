import Rule30.WatchHeadCanalSoloExactBoundary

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
def Avoid (i w : Nat) := f (i+w)=f i ∨ f (i+w+1)=f (i+1)
instance (i w : Nat) : Decidable (Avoid f i w) := by unfold Avoid;infer_instance

theorem quarter {i : Nat} (h : Changes f d i) : Avoid f i d := by
  have law : ∀x y z w : Bool,(x ^^ y)≠(z ^^ w) → (y=x ∨ w=z) := by decide +kernel
  rw [Changes,cross,cross,Nat.add_right_comm i 1 d] at h
  exact law _ _ _ _ h

theorem either {i : Nat} (h : Moved f d a i) : Avoid f i a ∨ Avoid f (i+d) a := by
  have law : ∀x y z w p q r s : Bool,
      (x ^^ y,z ^^ w)≠(p ^^ q,r ^^ s) →
        ((p=x ∨ r=z) ∨ (q=y ∨ s=w)) := by decide +kernel
  have t := h.2
  rw [edge,edge,cross,cross,cross,cross,Nat.add_right_comm i 1 d,
    Nat.add_right_comm (i+a) 1 d,Nat.add_right_comm i a d] at t
  exact law _ _ _ _ _ _ _ _ t

def choose (i : Nat) := if Avoid f i a then i else i+d
def Safe (i : Nat) := Avoid f i d ∧ Avoid f i a

theorem chosen (e : Turns f d) {i : Nat} (h : Moved f d a i) :
    i≤choose f d a i ∧ choose f d a i≤i+d ∧ Safe f d a (choose f d a i) := by
  unfold choose
  split
  · exact ⟨by omega,by omega,quarter _ _ h.1,by assumption⟩
  next u =>
    exact ⟨by omega,by omega,quarter _ _ (Trident.liftChange _ _ e h.1),
      (either f d a h).resolve_left u⟩

theorem rotate (e : Turns f d) {i w : Nat} (h : Avoid f i w) :
    Avoid f (i+d+d) w := by
  unfold Avoid
  rw [show i+d+d+w+1=i+w+1+d+d by omega,show i+d+d+w=i+w+d+d by omega,
    show i+d+d+1=i+1+d+d by omega,e,e,e,e]
  rcases h with u|u
  · left;rw [u]
  right;rw [u]

def align (i : Nat) := if f i then i else i+d+d
def Ready (i : Nat) := f i=true ∧ Safe f d a i

theorem aligned (e : Turns f d) {i : Nat} (h : Safe f d a i) :
    i≤align f d i ∧ align f d i≤i+2*d ∧ Ready f d a (align f d i) := by
  unfold align
  split
  · exact ⟨by omega,by omega,by assumption,h⟩
  next u =>
    exact ⟨by omega,by omega,by rw [e,Bool.eq_false_iff.mpr u];rfl,
      rotate f d e h.1,rotate f d e h.2⟩

def spot (c h : Nat) :=
  align f d (choose f d a (position f d a (Trident.seek f d 0 c) h))

theorem calibration (e : Turns f d) {c h : Nat} (l : d=2^c) (w : a*2^h=d) :
    spot f d a c h<5*d ∧ Ready f d a (spot f d a c h) := by
  obtain ⟨_,b,g⟩ := Trident.crossing _ _ e 0 _ l
  obtain ⟨_,r,z⟩ := shift _ _ _ e (by rw [l];exact Nat.two_pow_pos _) g w
  obtain ⟨_,t,y⟩ := chosen _ _ _ e z
  obtain ⟨_,u,x⟩ := aligned _ _ _ e y
  unfold spot;exact ⟨by omega,x⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
