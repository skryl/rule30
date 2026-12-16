import Rule30.CopperGuardMeetRank

/-!
An upper bound of two distinct initial words at a common genuine
generated Binary command with a shared physical upper suffix.
At the ordinary three-level Queue address there is no exceptional
extension at all, even when command indices and physical suffixes can differ.
-/
namespace Rule30.Copper.GuardMeet
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Pulse (Word)

theorem twoOnly {p q r : CTS.Program} {c d e : Clock} {u v w : Word}
    {i j k T : Nat} {R : Int}
    (a : Meeting p c u i T R) (b : Meeting q d v j T R) (f : Meeting r e w k T R)
    (h : c.P=d.P) (g : d.P=e.P)
    (s : ∀ m>R-↑T, c.x m=d.x m) (t : ∀ m>R-↑T, d.x m=e.x m)
    (l : u.length≤v.length) (n : v.length≤w.length) :
    u=v ∨ v=w := by
  rcases alternatives a b h s l with z|⟨_,j1,_⟩
  · exact Or.inl z.1
  rcases alternatives b f g t n with z|⟨k1,_⟩
  · exact Or.inr z.1
  have := (lock b f g t).1
  omega

theorem rawInjective (u v : Word) (e : Queue.body u=Queue.body v) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => rw [Queue.body,Queue.body] at e;omega
  | cons a u ih =>
    cases v with
    | nil => rw [Queue.body,Queue.body] at e;omega
    | cons b v =>
      rw [Queue.body,Queue.body] at e
      have h : a=b := by cases a <;> cases b <;> simp [Bool.toNat] at e ⊢ <;> omega
      subst b
      rw [ih v (by omega)]

theorem rawOnly {i j t : Nat} {u v a b : Word}
    (l : u.length≤i) (r : v.length≤j)
    (e : Queue.launch 0 u+t=Queue.launch (3*i) a)
    (f : Queue.launch 0 v+t=Queue.launch (3*j) b)
    (h : u.length≤j) (g : v.length≤i) : u=v := by
  let k := min i j
  have small (w : Word) (q : w.length≤k) : Queue.launch 0 w≤2^(3*k) :=
    Nat.le_trans (Queue.range ..).2
      (Nat.pow_le_pow_right (by decide) (by unfold Queue.limit;omega))
  have a1 : 2^(3*k)∣Queue.launch 0 u+t := by
    rw [e]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by unfold k;omega)) (Queue.aligned ..)
  have b1 : 2^(3*k)∣Queue.launch 0 v+t := by
    rw [f]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by unfold k;omega)) (Queue.aligned ..)
  have p := small u (by unfold k;omega)
  have q := small v (by unfold k;omega)
  have m := (Queue.range 0 u).1
  have n := (Queue.range 0 v).1
  obtain ⟨c,x⟩ := a1
  obtain ⟨d,y⟩ := b1
  have z : c=d := by
    rcases Nat.lt_trichotomy c d with k1|k1|k1
    · have w := Nat.mul_le_mul_left (2^(3*k)) (show c+1≤d by omega)
      rw [Nat.mul_succ] at w;omega
    · exact k1
    have w := Nat.mul_le_mul_left (2^(3*k)) (show d+1≤c by omega)
    rw [Nat.mul_succ] at w;omega
  have eq : Queue.launch 0 u=Queue.launch 0 v := by rw [z] at x;omega
  rw [Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at eq
  exact rawInjective _ _ (by omega)

private theorem shortened (v : Word) (i : Nat) :
    ∃ z m : Nat, 0<z ∧ z≤2^(3*i) ∧ Queue.launch 0 v=z+2^(3*i)*(2*m) := by
  by_cases p : v.length<i
  · refine ⟨Queue.launch 0 v,0,(Queue.range ..).1,?_,by simp⟩
    exact Nat.le_trans (Queue.range ..).2
      (Nat.pow_le_pow_right (by decide) (by unfold Queue.limit;omega))
  have a : Queue.limit 0 (v.take i)=3*i := by rw [Queue.limit,List.length_take];omega
  have b := (Queue.range 0 (v.take i)).2
  rw [a] at b
  have e : Queue.body (v.drop i)=2*(Queue.body (v.drop i)/2) := by
    cases v.drop i <;> rw [Queue.body] <;> omega
  refine ⟨_,Queue.body (v.drop i)/2,(Queue.range ..).1,b,?_⟩
  have g := Queue.added 0 (v.take i) (v.drop i)
  rw [List.take_append_drop,a,e,Nat.add_comm (2^(3*i)*_)] at g
  exact g

private theorem noLater {i j t : Nat} {u v a b : Word} (l : u.length≤i)
    (e : Queue.launch 0 u+t=Queue.launch (3*i) a)
    (f : Queue.launch 0 v+t=Queue.launch (3*j) b) : j≤i := by
  apply Nat.le_of_not_lt
  intro h
  have d : 2^(3*i+1)∣Queue.launch 0 v+t := by
    rw [f]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) (Queue.aligned ..)
  obtain ⟨z,m,p,q,g⟩ := shortened v i
  obtain ⟨c,r⟩ := d
  rw [Nat.pow_succ,Nat.mul_assoc,g] at r
  rw [Queue.formula (3*i)] at e
  obtain ⟨s,r1⟩ := Queue.range 0 u
  have r2 : Queue.launch 0 u≤2^(3*i) := Nat.le_trans r1
    (Nat.pow_le_pow_right (by decide) (by unfold Queue.limit;omega))
  have v : Queue.body a%2=0 := by cases a <;> rw [Queue.body] <;> omega
  have f1 : 2^(3*i)*(Queue.body a+1+2*m)+z=2^(3*i)*(2*c)+Queue.launch 0 u := by
    rw [Nat.mul_add _ (Queue.body a+1)];omega
  rcases (show Queue.body a+1+2*m<2*c ∨ 2*c<Queue.body a+1+2*m by omega) with a1|a1
  · have h1 := Nat.mul_le_mul_left (2^(3*i)) a1
    rw [Nat.mul_succ] at h1
    omega
  have h1 := Nat.mul_le_mul_left (2^(3*i)) a1
  rw [Nat.mul_succ] at h1
  omega

theorem ordinary {i j t : Nat} {u v a b : Word} (l : u.length≤i) (r : v.length≤j)
    (e : Queue.launch 0 u+t=Queue.launch (3*i) a)
    (f : Queue.launch 0 v+t=Queue.launch (3*j) b) : i=j ∧ u=v := by
  have x := noLater l e f
  have y := noLater r f e
  exact ⟨by omega,rawOnly l r e f (by omega) (by omega)⟩

end Rule30.Copper.GuardMeet
