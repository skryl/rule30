import Rule30.CopperGuardMeetResult

/-!
How two launches can coincide after consuming both initial words.
For an ordered pair of distinct Binary inputs the longer one must
be precisely the shorter one, then a one, then zeros. They meet
at the very first fully generated command of the longer input.
-/
namespace Rule30.Copper.GuardMeet
open Rotor.Front.Pair.Compass
open Queue.Binary (body age)
open Pulse (Word)

def extension (w : Word) (k : Nat) :=
  w++true::List.replicate (k-w.length-1) false

theorem growth (w : Word) {k : Nat} (h : w.length<k) :
    body (extension w k)=body w+2^k := by
  have z (n : Nat) : body (List.replicate n false)+1=2^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,body,Nat.pow_succ,←ih]
      simp [Bool.toNat];omega
  rw [extension,Queue.Binary.appended,body,Bool.toNat_true,show
    1+1+2*body (List.replicate (k-w.length-1) false)=2^(k-w.length) by
      conv => rhs;rw [←show k-w.length-1+1=k-w.length by omega,Nat.pow_succ,←z]
      omega,←Nat.pow_add,show w.length+(k-w.length)=k by omega]

theorem jump {k t : Nat} {u v a b : Word}
    (e : age 0 u+t=age k a) (f : age 0 v+t=age k b) :
    body v+2^k*body a=body u+2^k*body b := by
  rw [age,age,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.mul_left_comm _ 2] at e f
  omega

theorem possibilities {k t : Nat} {u v a b : Word} (l : u.length≤v.length) (r : v.length≤k)
    (e : age 0 u+t=age k a) (f : age 0 v+t=age k b) :
    (u=v ∧ a=b) ∨
    (u.length<k ∧ v.length=k ∧ v=extension u k ∧ body b=body a+1) := by
  have s := jump e f
  obtain ⟨x,y⟩ := Queue.Binary.bounds u
  obtain ⟨z,w⟩ := Queue.Binary.bounds v
  rw [Nat.pow_succ] at y w
  have j := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) l
  have n := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) r
  by_cases p : body b<body a
  · have g := Nat.mul_le_mul_left (2^k) (show body b+1≤body a by omega)
    rw [Nat.mul_succ] at g
    omega
  by_cases p' : body a+2≤body b
  · have g := Nat.mul_le_mul_left (2^k) p'
    rw [Nat.mul_add] at g
    omega
  rcases (show body b=body a ∨ body b=body a+1 by omega) with g|g
  · rw [g] at s
    exact Or.inl ⟨Queue.Binary.injective _ _ (by omega),Queue.Binary.injective _ _ g.symm⟩
  rw [g,Nat.mul_succ] at s
  have h : u.length<k := by
    by_cases q : u.length=k
    · rw [q] at x;omega
    omega
  have m : v.length=k := by
    by_cases q : v.length<k
    · have e := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) q
      rw [Nat.pow_succ] at e
      omega
    omega
  exact Or.inr ⟨h,m,Queue.Binary.injective _ _ (by rw [growth u h];omega),g⟩

theorem sharp :
    input true=extension (input false) 3 ∧
      body (current true 3).tape=body (current false 3).tape+1 ∧
      stamp true 3=stamp false 3 := by decide +kernel

end Rule30.Copper.GuardMeet
