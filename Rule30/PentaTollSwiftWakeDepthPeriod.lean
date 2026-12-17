import Rule30.PentaTollSwiftWakeDepthClock

/-!
The least positive period of the moving carrier at a depth-n
crossing is exactly a power of two strictly larger than 2^n.
Arbitrary periods of that bit are multiples of this least one.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Depth
open Transit.Front (Rays)
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {x : Row} {j : Int} {r : Nat → Int} {a b t n : Nat}

theorem Period.rem (f : Period x j a) (g : Period x j b) : Period x j (a%b) := by
  intro t
  have e := f t
  rw [←Nat.mod_add_div a b,←Nat.add_assoc,g.multiple] at e
  exact e

theorem Period.gcd (f : Period x j a) (g : Period x j b) : Period x j (Nat.gcd a b) := by
  induction a,b using Nat.gcd.induction with
  | H0 b => rw [Nat.gcd_zero_left];exact g
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    exact ih (g.rem f) f

private theorem divide {d k : Nat} (e : d ∣ 2^k) : ∃ m,m≤k ∧ d=2^m := by
  induction k generalizing d with
  | zero => exact ⟨0,by omega,Nat.dvd_one.mp e⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at e
    by_cases p : d%2=0
    · have q : 2*(d/2) ∣ 2*2^k := by rwa [show 2*(d/2)=d by omega]
      obtain ⟨m,l,z⟩ := ih (Nat.dvd_of_mul_dvd_mul_left (by decide) q)
      exact ⟨m+1,by omega,by rw [Nat.pow_succ,←z];omega⟩
    obtain ⟨u,w⟩ := e
    have z := congrArg (fun i => i%2) w
    dsimp only at z
    rw [Nat.mul_mod 2,Nat.mul_mod d,show d%2=1 by omega] at z
    have q : u%2=0 := by simpa using z.symm
    have f : 2^k=d*(u/2) := by
      rw [show u=2*(u/2) by omega,Nat.mul_left_comm d 2] at w
      omega
    obtain ⟨m,l,z⟩ := ih (show d ∣ 2^k from ⟨_,f⟩)
    exact ⟨m,by omega,z⟩

private theorem shortest {k : Nat} (e : Period x j (2^k)) :
    ∃ m,Period x j (2^m) ∧ ∀ p,Period x j p → 2^m ∣ p := by
  induction k with
  | zero => exact ⟨0,e,fun p _ => by simp⟩
  | succ k ih =>
    by_cases v : Period x j (2^k)
    · exact ih v
    refine ⟨k+1,e,fun p u => ?_⟩
    have a := e.gcd u
    obtain ⟨m,l,b⟩ := divide (Nat.gcd_dvd_left (2^(k+1)) p)
    by_cases g : m=k+1
    · rw [←g,←b]
      exact Nat.gcd_dvd_right _ _
    obtain ⟨d,z⟩ := Nat.pow_dvd_pow 2 (show m≤k by omega)
    rw [b] at a
    exact False.elim (v (z.symm ▸ a.multiple d))

theorem Cross.exactPeriod (h : Cross x j t n) (v : Rays x 1 r) :
    ∃ m,n<m ∧ ∀ p,Period x (ray j t) p ↔ 2^m ∣ p := by
  obtain ⟨b,k,_,e⟩ := h.dyadic v
  obtain ⟨m,f,g⟩ := shortest e
  refine ⟨m,Nat.lt_of_not_ge (fun a => b m a f),fun p => ⟨g p,?_⟩⟩
  rintro ⟨q,rfl⟩
  exact f.multiple q

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Depth
