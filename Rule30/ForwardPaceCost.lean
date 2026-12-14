import Rule30.ForwardPaceScan

/-!
Counting ticks on the adaptive walk. At a first contact the next
duration doubles. At a nonterminal second contact it quadruples.
The total bound is linear in the scanned depth times a power of
two indexed by the source step, independent of the launch rank.
-/
namespace Rule30.ForwardPace
open ForwardSlice
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open CTS (Program)

def level : Stage → Nat
  | .stopped => 0
  | .waiting c => c.head+1
  | .half c _ _ => c.head+2

def cost (r : Device) (f : Source) (m : Option Nat) : Stage → Nat → Nat → Nat → Nat
  | _,_,_,0 => 0
  | s,k,b,n+1 => width r s+
      cost r f m (query r f m s k b).1 (k+1) (b+width r s) n

theorem growth (r : Device) (f : Source) (m : Option Nat) (s : Stage) (k : Nat) :
    let v := (pulse r f m k s).1
    v=.stopped ∨ v=s ∨
      (level v=level s+1 ∧ width r v=2*width r s) ∨
      (level v=level s+2 ∧ width r v=4*width r s) := by
  cases s with
  | stopped => exact .inl rfl
  | waiting c =>
    simp only [pulse]
    split
    · right;right;left
      simp only [level,width,Nat.pow_succ _ (c.head+2),←Nat.mul_assoc]
      exact ⟨trivial,by rw [Nat.mul_assoc 2,Nat.mul_comm _ 2]⟩
    exact .inr (.inl rfl)
  | half c a b =>
    simp only [pulse]
    split
    · simp only [complete,resume]
      split
      · exact .inl rfl
      right;right;right
      simp only [level,width,(Control.shift _ _ _ 0).2.1,future]
      rw [Nat.pow_add _ (c.head+3) 2,←Nat.mul_assoc]
      exact ⟨trivial,Nat.mul_comm _ _⟩
    exact .inr (.inl rfl)

theorem widthBound (r : Device) (s : Stage) (j : Nat) (h : level s≤j+1) :
    width r s≤r.P*2^(j+2) := by
  cases s with
  | stopped =>
    have p := positive r (.waiting start)
    have z : 0<r.P := Nat.pos_of_mul_pos_right p
    exact Nat.mul_pos z (Nat.two_pow_pos _)
  | waiting c =>
    simp only [level] at h
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : c.head+2≤j+2))
  | half c x y =>
    simp only [level] at h
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : c.head+3≤j+2))

variable {p : Program} {w : Word} {f : Source} {k : Nat} {s : Stage}

theorem noHit (g : genuine p w f) (m : Option Nat) (u : k<depth p (level s)) :
    (pulse (device p) f m k s).1=s := by
  cases s <;> simp only [level] at u <;>
    simp only [pulse,ForwardSlice.period,g.before _ _ _ u,Bool.false_eq_true,if_false]

theorem within (g : genuine p w f) (m : Option Nat) (j : Nat) (z : k<depth p j)
    (h : level s≤j+1) : level (pulse (device p) f m k s).1≤j+1 := by
  by_cases l : j≤level s
  · have t : depth p j≤depth p (level s) := by
      rcases Nat.eq_or_lt_of_le l with a|a
      · rw [a];exact Nat.le_refl _
      exact Nat.le_of_lt (farther p a)
    rwa [noHit g m (Nat.lt_of_lt_of_le z t)]
  rcases growth (device p) f m s k with e|e|⟨e,_⟩|⟨e,_⟩
  · rw [e];exact Nat.zero_le _
  · rw [e];exact h
  · rw [e];omega
  rw [e];omega

theorem bound (g : genuine p w f) (m : Option Nat) (j : Nat)
    (b n : Nat) (v : valid p s k) (h : level s≤j+1) (z : k+n≤depth p j+1) :
    cost (device p) f m s k b n≤n*((device p).P*2^(j+2)) := by
  induction n generalizing b k s with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost,Nat.succ_mul,Nat.add_comm _ ((device p).P*_)]
    apply Nat.add_le_add (widthBound _ _ _ h)
    cases n with
    | zero => simp [cost]
    | succ n =>
      rw [record g v]
      exact ih _ (preserved g v _) (within g m j (by omega) h) (by omega)

end Rule30.ForwardPace
