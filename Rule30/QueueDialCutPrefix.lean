import Rule30.QueueDialPrismResult

/-! On the open interval just after any positive multiple of a
packet power, the stationary Tint stream is independent of the
multiple. This includes first-visit flags and all blank ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cut
open Pulse (Word)
open Tint (power)
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable (p : CTS.Program) (w : Word)

theorem divides {i j : Nat} (h : i≤j) : power p w i ∣ power p w j :=
  Nat.pow_dvd_pow _ (by unfold Tint.rank;omega)

theorem shifted (i k x : Nat) (g : power p w (i+1)∣x) (h : 0<x) :
    Tint.output p w (x+power p w i*(2*k+1))=some (i%3,false) := by
  obtain ⟨a,f⟩ := g
  have l : a≠0 := by intro z;rw [z,Nat.mul_zero] at f;omega
  have e : x+power p w i*(2*k+1)=power p w i*(2*(a+k)+1) := by
    rw [f,Prism.twice,Nat.mul_assoc,←Nat.mul_add]
    congr 1;omega
  rw [Tint.received p w _ _ _ e,decide_eq_false (by omega)]

theorem shadow (j x y d : Nat) (a : power p w j∣x) (b : power p w j∣y)
    (h : 0<x) (g : 0<y) (u : 0<d) (v : d<power p w j) :
    Tint.output p w (x+d)=Tint.output p w (y+d) := by
  by_cases l : power p w 0∣d
  · obtain ⟨m,e⟩ := l
    have f : 0<m := by
      by_cases z : m=0
      · rw [z,Nat.mul_zero] at e;omega
      omega
    obtain ⟨i,k,r⟩ := Ruler.decompose m f
    have s : d=power p w i*(2*k+1) := by rw [Tint.scaled,Nat.mul_assoc,←r,e]
    have q : power p w i≤d := s ▸ Nat.le_mul_of_pos_right _ (by omega)
    have z : i+1≤j := Nat.lt_of_not_ge fun t => by have := Tint.earlier p w t;omega
    rw [s,shifted p w i k x (Nat.dvd_trans (divides p w z) a) h,
      shifted p w i k y (Nat.dvd_trans (divides p w z) b) g]
  have no (m : Nat) (r : power p w j∣m) : Tint.output p w (m+d)=none := by
    apply Tint.blank
    right;rw [Tint.base]
    intro e;apply l
    exact (Nat.dvd_add_iff_right (Nat.dvd_trans (divides p w (Nat.zero_le j)) r)).mpr e
  rw [no x a,no y b]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cut
