import Rule30.QueueDialWakePath

/-! Physical timing. One tick of delay suffices to copy a pulse to
the next western pair. The travelling probe and this delayed copy
advance by precisely the same number of ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

def send (x : Nat → Bool) : Nat → Nat → Bool
  | 0,t => x t
  | _+1,0 => false
  | k+1,t+1 => send x k t

theorem delayed (x : Nat → Bool) (k t : Nat) : send x k (t+k)=x t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [←Nat.add_assoc,send,ih]

def clock (s z : Nat) := 1+s+z
def siteAt (t z : Nat) : Int := ↑t-1-2*↑z

theorem neighbor (s z : Nat) :
    clock s (z+1)=clock s z+1 ∧ siteAt (clock s (z+1)) (z+1)=siteAt (clock s z) z-1 := by
  unfold siteAt clock;omega

def chain (x : Nat → Bool) (t u : Nat) :=
  0<u ∧ x (t+u)=true ∧ ∀d,0<d → d<u → x (t+d)≠true

def train (x : Nat → Bool) (t : Nat) : Nat → Nat → Prop
  | 0,d => d=0
  | k+1,d => ∃u v,chain x t u ∧ train x (t+u) k v ∧ d=u+v

variable (p : CTS.Program) (w : Word)

def origin (m t : Nat) := carry p w (t-1-m/2) (m+1)

/-- Received at pair z from the previously marked side m. -/
def wire (m z : Nat) := send (origin p w m) (z-m/2)

theorem source (s m z : Nat) (g : m/2≤z) :
    wire p w m z (clock s z)=carry p w s (m+1) := by
  rw [wire,show clock s z=clock s (m/2)+(z-m/2) by unfold clock;omega,
    delayed,origin,show clock s (m/2)-1-m/2=s by unfold clock;omega]

theorem heard (s m z k d : Nat) (g : m/2≤z) :
    train (wire p w m z) (clock s z) k d ↔ wait p w m s k d := by
  induction k generalizing s d with
  | zero => rfl
  | succ k ih =>
    have e (u : Nat) : clock s z+u=clock (s+u) z := by unfold clock;omega
    have a (u : Nat) : chain (wire p w m z) (clock s z) u ↔ ring p w m s u := by
      simp only [chain,e,source p w _ _ _ g,ring]
    simp only [train,wait,a,e,ih]

/-- Physical site at every tick of an interval. Wait on the initial
pair until L, then travel west for exactly the number of new pairs,
then continue east. -/
def track (z q L t : Nat) := siteAt t (min q (z+(t-L)))

theorem speed (z q L t : Nat) :
    track z q L (t+1)=track z q L t+1 ∨ track z q L (t+1)=track z q L t-1 := by
  unfold track siteAt;omega

theorem approach (s z q t : Nat) (h : z≤q) (u : t≤clock s z) :
    track z q (clock s z) t=siteAt t z := by
  unfold track siteAt;omega

theorem depart (s z q t : Nat) (u : clock s q≤t) :
    track z q (clock s z) t=siteAt t q := by
  unfold track siteAt clock;unfold clock at u;omega

theorem crossing (s z q m : Nat) (h : z≤m/2) (u : m/2≤q) :
    let t := clock s (m/2)
    localBit p w s m=(run ((Bearing.code p).row w) t
      (track z q (clock s z) t-↑(m%2:Nat)) != Skate.phase (m/2) (m%2)) := by
  intro t
  rw [physical]
  unfold t track siteAt clock
  congr 2 <;> omega

theorem response (s z m e : Nat) (h : s≤e) :
    let t := clock e (m/2)
    localBit p w e m=(run ((Bearing.code p).row w) t
      (track z (m/2) (clock s z) t-↑(m%2:Nat)) != Skate.phase (m/2) (m%2)) := by
  intro t
  rw [physical,depart _ _ _ _ (by unfold t clock;omega)]
  unfold t siteAt clock
  congr 2 <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
