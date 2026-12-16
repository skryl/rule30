import Rule30.CopperGuardGate
import Rule30.CompassQueueEchoRun

/-!
A forward scout retains a packet launch as reference. It counts
successive rows with strictly longer source-facing blank runs.
An initial overrun shorter than one reference period loses no hit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
open Pulse (Word)
open CTS (Program)
open Queue (launch body)
open Queue.Echo (Trace Launch compareAt Later)

def Wins (L : Trace) (s : Nat) (r : Nat) : Nat → Nat → Prop
  | 0, t => t=r
  | n+1, t => ∃ u, Wins L s r n u ∧ Later L s u t

variable {L : Trace} {s r a t j m n : Nat} {w : Word} {p : Program}

theorem Wins.unique (h : Wins L s r n a) (g : Wins L s r n t) : a=t := by
  induction n generalizing a t with
  | zero => exact Eq.trans h (Eq.symm g)
  | succ n ih =>
    obtain ⟨x,b,c⟩ := h
    obtain ⟨y,d,e⟩ := g
    obtain rfl := ih b d
    exact c.unique e

theorem Wins.advances (h : Wins L s r n t) : r≤t := by
  induction n generalizing t with
  | zero => rw [Wins] at h;omega
  | succ n ih =>
    obtain ⟨x,b,c⟩ := h
    have := ih b
    have := c.1
    omega

theorem Wins.split (h : Wins L s r (m+n) t) :
    ∃ a, Wins L s r m a ∧ Wins L s a n t := by
  induction n generalizing t with
  | zero => exact ⟨t,h,rfl⟩
  | succ n ih =>
    obtain ⟨u,f,g⟩ := h
    obtain ⟨a,v,b⟩ := ih f
    exact ⟨a,v,u,b,g⟩

theorem firstAfter (h : Launch p L s j w) (i : Nat)
    (u : s≤r) (l : r<s+(2*i+1)*2^j) (b : s+(2*i+1)*2^j≤r+2^(j+1)) :
    Later L s r (s+(2*i+1)*2^j) := by
  have hit : 2^(j+1) ∣ launch j w+(2*i+1)*2^j := by
    rw [Queue.formula,Nat.mul_comm (2*i+1),←Nat.mul_add,Nat.pow_succ,←Queue.twice w]
    exact Nat.mul_dvd_mul_left _ (by omega)
  refine ⟨l,?_,?_⟩
  · simpa only [decide_eq_true hit] using h.scan ((2*i+1)*2^j)
  intro k lo hi
  have ne : ¬2^(j+1) ∣ launch j w+(k-s) := by
    intro d
    have a : 2^(j+1) ∣ s+(2*i+1)*2^j-k := by
      rw [show s+(2*i+1)*2^j-k=(launch j w+(2*i+1)*2^j)-(launch j w+(k-s)) by omega]
      exact Nat.dvd_sub hit d
    have := Nat.le_of_dvd (by omega : 0<s+(2*i+1)*2^j-k) a
    omega
  simpa only [Nat.add_sub_of_le (by omega : s≤k),decide_eq_false ne] using h.scan (k-s)

def Near (s r j : Nat) := s≤r ∧ r<s+2^j

theorem wins (h : Launch p L s j w) (g : Near s r j) (i : Nat) :
    Wins L s r (i+1) (s+(2*i+1)*2^j) := by
  have a := Nat.two_pow_pos j
  have z : 2^(j+1)=2^j*2 := Nat.pow_succ ..
  induction i with
  | zero =>
    obtain ⟨u,v⟩ := g
    exact ⟨r,rfl,firstAfter h 0 u (by omega) (by omega)⟩
  | succ i ih =>
    have e : (2*(i+1)+1)*2^j=(2*i+1)*2^j+2*2^j := by
      rw [show 2*(i+1)+1=2*i+1+2 by omega,Nat.add_mul]
    exact ⟨_,ih,firstAfter h (i+1) (by omega) (by omega) (by omega)⟩

def early (s j : Nat) := s+603*2^j
def late (s j : Nat) := s+1627*2^j

theorem candidates (h : Launch p L s j w) (g : Near s r j) :
    Wins L s r 302 (early s j) ∧ Wins L s (early s j) 512 (late s j) := by
  have a : Wins L s r 302 (early s j) := wins h g 301
  have b : Wins L s r (302+512) (late s j) := wins h g 813
  obtain ⟨x,d,e⟩ := b.split
  rw [a.unique d]
  exact ⟨d,e⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
