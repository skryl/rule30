import Rule30.QueueDialAnchorRay

/-! Latches travel east from the first marks. The westbound comparison
counts previously marked rays modulo three until its first mismatch,
then forwards one bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
open Pulse (Word)
open Gong (release)
open Ruler (frame)
open Ripple (Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def past (x : Row) (z : Nat) : Nat → Bool
  | 0 => false
  | a+1 => past x z a || flash x a z

def color (x : Row) (a : Nat) : Nat → Nat
  | 0 => 0
  | z+1 => if past x z a then (color x a z+1)%3 else color x a z

def wire (x : Row) (a : Nat) : Nat → Light
  | 0 => none
  | z+1 => if flash x a z then Sieve.bit (some (color x a z)) else wire x a z

theorem dark (x : Row) (z : Nat) : wire x 0 z=none := by
  induction z with
  | zero => rfl
  | succ z ih => rw [wire,if_neg (quiet _ _),ih]

theorem stored (x : Row) (z a : Nat) :
    past x z a=true ↔ ∃u,u<a ∧ flash x u z=true := by
  induction a with
  | zero => simp [past]
  | succ a ih =>
    rw [past,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨u,l,h⟩|h)
      · exact ⟨u,by omega,h⟩
      exact ⟨a,by omega,h⟩
    rintro ⟨u,l,h⟩
    by_cases g : u=a
    · subst u;exact .inr h
    exact .inl ⟨u,by omega,h⟩

theorem stable (x : Row) (a s t : Nat) (l : s≤t)
    (g : ∀z,s≤z → z<t → past x z a≠true) : color x a t=color x a s := by
  induction t with
  | zero => rw [show s=0 by omega]
  | succ t ih =>
    by_cases e : s=t+1
    · rw [e]
    rw [color,if_neg (g _ (by omega) (by omega))]
    exact ih (by omega) (fun z y r => g z y (by omega))

variable (w : Word)

theorem positions (a z : Nat) (g : past (seed w) z a=true) : ∃i,z=depth w i := by
  obtain ⟨u,l,h⟩ := (stored ..).mp g
  by_cases e : u=0
  · subst u;exact False.elim (quiet _ _ h)
  obtain ⟨i,d,y⟩ := Ruler.decompose u (by omega)
  exact ⟨i,(emits w u i d y _).mp h⟩

theorem lit (a i : Nat) (l : 2^i<a) : past (seed w) (depth w i) a=true :=
  (stored ..).mpr ⟨_,l,(emits w (2^i) i 0 (by simp) _).mpr rfl⟩

theorem numbered (a k : Nat) (l : 2^k≤a) : color (seed w) a (depth w k)=k%3 := by
  induction k with
  | zero =>
    have h : color (seed w) a (depth w 0)=color (seed w) a 0 := by
      apply stable _ _ _ _ (Nat.zero_le _)
      intro z _ m g
      obtain ⟨j,f⟩ := positions w _ _ g
      cases j with
      | zero => omega
      | succ j => have := ordered w (show 0<j+1 by omega);omega
    rw [h];rfl
  | succ k ih =>
    have f := ordered w (show k<k+1 by omega)
    have h : color (seed w) a (depth w (k+1))=color (seed w) a (depth w k+1) := by
      apply stable _ _ _ _ (by omega)
      intro z g b m
      obtain ⟨j,e⟩ := positions w _ _ m
      rcases Nat.lt_trichotomy j k with y|y|y
      · have := ordered w y;omega
      · subst j;omega
      by_cases q : j=k+1
      · subst j;omega
      have := ordered w (show k+1<j by omega);omega
    have u : 2^k<a := by have := Nat.two_pow_pos k;rw [Nat.pow_succ] at l;omega
    rw [h,color,if_pos (lit w a k u),ih (by omega)]
    omega

theorem carried (a i k z : Nat) (g : a=2^i*(2*k+1)) (f : depth w i<z) :
    wire (seed w) a z=Sieve.bit (some (i%3)) := by
  have u : 2^i≤a := by rw [g];exact Nat.le_mul_of_pos_right _ (by omega)
  induction z with
  | zero => omega
  | succ z ih =>
    rw [wire]
    by_cases e : z=depth w i
    · subst z
      rw [if_pos ((emits w a i k g _).mpr rfl),numbered w a i u]
    rw [if_neg (fun h => e ((emits w a i k g _).mp h))]
    exact ih (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
