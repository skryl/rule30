import Rule30.DoubleRelayBobbinTrackHeddleUniqueQueue

/-! Causal speed bounds, including all payload digits. Delays are
ordinary Rule 30 time. Positions are fixed geometric coordinates. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same)
open HiddenTile.Fir (view view_run)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Pulse (Word)

variable {c : Clock} {a j r t s : Nat} {i z : Int} {w : Word} {y : Row}

theorem fast (h : At c.x a i) (e : available c j w t)
    {m : Nat} (l : m≤body w+1) :
    ↑m * (↑t-(position c (j+1) t-i+↑a+8)) ≤ 2*(↑t+↑(c.P*c.E:Nat)) := by
  have g := tap h (j+1)
  have b : ↑t-(position c (j+1) t-i+↑a+8)≤(↑(c.P*2^(j+1):Nat):Int) := by
    unfold position
    omega
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left b (show (0:Int)≤↑m by omega))
  have u : m*(c.P*2^(j+1))≤2*(t+c.P*c.E) := by
    rw [show m*(c.P*2^(j+1))=2*(c.P*(2^j*m)) by rw [Nat.pow_succ];ac_rfl]
    apply Nat.mul_le_mul_left
    have f := Nat.mul_le_mul_left c.P (Nat.mul_le_mul_left (2^j) l)
    rw [available,formula] at e
    omega
  have k := Int.ofNat_le.mpr u
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.natCast_add] at k
  exact k

theorem headSpeed (h : At c.x a i) (e : available c j w t) (v : w≠[]) :
    3*↑t ≤ 5*(position c (j+1) t-i+↑a+8) + 2*↑(c.P*c.E:Nat) := by
  have l : 5≤body w+1 := by
    cases w with
    | nil => contradiction
    | cons b w => rw [body];omega
  have := fast h e l
  omega

theorem growingSpeed (h : At c.x a i) (e : available c j w t) (v : w≠[]) :
    ↑(2^(3*w.length-1)+1:Nat)*(↑t-(position c (j+1) t-i+↑a+8))
      ≤2*(↑t+↑(c.P*c.E:Nat)) := by
  apply fast h e
  have d := top v
  have p : 0<3*w.length := by have := List.length_pos_iff.mpr v;omega
  rw [show 3*w.length=3*w.length-1+1 by omega,Nat.pow_succ] at d
  omega

/-- The two lower rails per symbol include every payload ray.
The final seal of the last symbol is excluded. -/
theorem payload (h : At c.x a i) (e : available c j w t)
    (v : w≠[]) (l : r+1<limit j w) :
    ↑t+↑(c.P*2^j:Nat) ≤ 2*(position c r t-i+↑a+8)+↑(c.P*c.E:Nat) := by
  have z := Nat.mul_le_mul_left c.P (occupied v l)
  rw [Nat.pow_succ,Nat.mul_add,←Nat.mul_assoc] at z
  have := tap h r
  unfold available at e
  unfold position
  omega

theorem inCone (d : run c.x (t+s) z≠run y s z) :
    ∃k : Int,k≤z+↑s ∧ run c.x t k≠y k := by
  apply Classical.byContradiction
  intro f
  apply d
  rw [run_add]
  apply light_cone
  intro k _ b
  exact Classical.byContradiction (fun u => f ⟨k,b,u⟩)

theorem headDelay (h : At c.x a i) (e : available c j w t) (v : w≠[])
    (edit : ∀k,run c.x t k≠y k → k=position c (j+1) t)
    (d : run c.x (t+s) z≠run y s z) :
    3*↑t≤5*(z-i+↑a+8+↑s)+2*↑(c.P*c.E:Nat) := by
  obtain ⟨k,u,r⟩ := inCone d
  have := edit k r
  have := headSpeed h e v
  omega

theorem delay (h : At c.x a i) (e : available c j w t) (v : w≠[])
    (edit : ∀k,run c.x t k≠y k → ∃r,r+1<limit j w ∧ k=position c r t)
    (d : run c.x (t+s) z≠run y s z) :
    ↑t+↑(c.P*2^j:Nat) ≤ 2*(z-i+↑a+8+↑s)+↑(c.P*c.E:Nat) := by
  obtain ⟨k,u,r⟩ := inCone d
  obtain ⟨r,l,m⟩ := edit k r
  have := payload h e v l
  omega

/-- Even an eastbound observer travelling at half speed needs
unbounded extra time to see interventions on the payload. -/
theorem half (h : At c.x a i) (e : available c j w t) (v : w≠[])
    (edit : ∀k,run c.x t k≠y k → ∃r,r+1<limit j w ∧ k=position c r t)
    (d : run c.x (t+s) z≠run y s z) {b : Nat}
    (l : 2*(z-i)≤↑t+↑s+↑b) : c.P*2^j≤3*s+2*a+16+c.P*c.E+b := by
  have := delay h e v edit d
  omega

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique
