import Rule30.TwoSixValveLearn

/-!
A binary antiperiodic time series has exactly half its bits
equal to either chosen symbol in every full cycle. Choose
the anchor's own symbol, so the final event of the cycle
occurs precisely at the next occurrence of its phase.
-/
namespace Rule30.Two.Six.Valve.Learn
open Arithmetic (Tape)
open Track (Anti)

def same (x : Tape) (a : Nat) : Tape := fun k => x (a+k+1) == x a

def ring (x : Tape) (i a k : Nat) := (watch (same x a) i k).2

variable {x : Tape} {a p i k n : Nat}

theorem symbols (h : Anti x p) (a : Nat) : Anti (same x a) p := by
  intro k
  rw [same,same,show a+(k+p)+1=a+k+1+p by omega,h]
  cases x (a+k+1) <;> cases x a <;> rfl

theorem periodic (h : Anti x p) (a : Nat) : x (p*2+a)=x a := by
  rw [show p*2+a=a+p+p by omega,h,h,Bool.not_not]

theorem last (h : Anti x p) (l : 0<p) (a : Nat) :
    same x a (p*2-1)=true := by
  rw [same,show a+(p*2-1)+1=p*2+a by omega,periodic h]
  exact beq_self_eq_true _

theorem count_mono (x : Tape) (l : k≤n) : count x k≤count x n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => rw [←Nat.add_assoc,count];omega

theorem half (h : Anti x p) (n : Nat) :
    count x (p+n)+count x n=count x p+n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [←Nat.add_assoc,count,count,Nat.add_comm p,h]
    rw [Nat.add_comm p n] at ih
    cases x n <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem balanced (h : Anti x p) : count x (p*2)=p := by
  have g := half h p
  rw [Nat.mul_two];omega

theorem counts (h : Anti x p) (n : Nat) :
    count x (p*2+n)=p+count x n := by
  induction n with
  | zero => simp [count,balanced h]
  | succ n ih => rw [←Nat.add_assoc,count,count,periodic h,ih,Nat.add_assoc]

theorem initial (h : Anti x (2^i)) (e : x (2^i*2-1)=true) (k : Nat)
    (l : k+1<2^i*2) : (watch x i (k+1)).2=false := by
  have a := count_mono x (show k+1≤2^i*2-1 by omega)
  have b := balanced h
  have g : count x (2^i*2-1)+1=2^i := by
    have u : count x (2^i*2-1+1)=2^i := by rw [Nat.sub_add_cancel (by omega)];exact b
    rw [count,e,Bool.toNat_true] at u
    exact u
  cases v : (watch x i (k+1)).2 with
  | false => rfl
  | true =>
    obtain ⟨y,t⟩ := (fired x i k).mp v
    have p : 0<count x (k+1) := by rw [count,y,Bool.toNat_true];omega
    have := Nat.le_of_dvd p t
    omega

theorem returns (h : Anti x (2^i)) (e : x (2^i*2-1)=true) (k : Nat) :
    (watch x i k).2=true ↔ 2^i*2 ∣ k := by
  have p := Nat.two_pow_pos i
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases z : k=0
    · rw [z];exact ⟨fun _ => Nat.dvd_zero _,fun _ => rfl⟩
    by_cases l : k<2^i*2
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
      rw [initial h e k l]
      exact iff_of_false (by decide) (fun d => by have := Nat.le_of_dvd (by omega) d;omega)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    rw [←Nat.dvd_add_iff_right (Nat.dvd_refl _)]
    cases d with
    | zero =>
      have y := fired x i (2^i*2-1)
      rw [Nat.sub_add_cancel (by omega),balanced h,e] at y
      rw [Nat.add_zero]
      exact ⟨fun _ => Nat.dvd_zero _,fun _ => y.mpr ⟨rfl,Nat.dvd_refl _⟩⟩
    | succ d =>
      have a := ih (d+1) (by omega)
      rw [fired] at a
      rw [←Nat.add_assoc,fired,periodic h,Nat.add_assoc,counts h,
        ←Nat.dvd_add_iff_right (Nat.dvd_refl _)]
      exact a

theorem exact_clock (h : Anti x (2^i)) (a k : Nat) :
    ring x i a k=true ↔ 2^(i+1) ∣ k := by
  rw [ring,Nat.pow_succ]
  exact returns (symbols h a) (last h (Nat.two_pow_pos _) a) k

end Rule30.Two.Six.Valve.Learn
