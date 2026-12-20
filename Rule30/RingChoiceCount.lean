import Rule30.RingSignal

/-!
A density bound for freely assignable coordinates of binary signatures.
Among 2^(6k) distinct signatures of length 12k, some k positions
admit every assignment. The proof uses the two sections at the first
coordinate, weighting unrestricted coordinates by a factor of four.
-/
namespace Rule30.RingChoice
set_option Elab.async false
set_option maxHeartbeats 3000000

abbrev Word := List Bool
abbrev Family := Word → Prop

def pick {α : Type} : Word → List α → List α
  | true::m, x::xs => x :: pick m xs
  | false::m, _::xs => pick m xs
  | _, _ => []

def pop (m : Word) := m.count true

def Full (A : Family) (m : Word) : Prop :=
  ∀ v : Word, v.length=pop m → ∃ w, w.length=m.length ∧ A w ∧ pick m w=v

def Small (A : Family) (n k : Nat) : Prop :=
  ∀ m, m.length=n → k≤pop m → ¬Full A m

def sectionAt (A : Family) (b : Bool) : Family := fun w => A (b::w)
def either (A : Family) : Family := fun w => A (false::w) ∨ A (true::w)
def both (A : Family) : Family := fun w => A (false::w) ∧ A (true::w)

open Classical in
noncomputable def mass : Nat → Family → Nat
  | 0,A => if A [] then 1 else 0
  | n+1,A => mass n (sectionAt A false)+mass n (sectionAt A true)

variable {A B : Family} {n k : Nat}

theorem split_mass (n : Nat) (A : Family) :
    mass n (either A)+mass n (both A)=mass (n+1) A := by
  suffices ∀ F G : Family, mass n (fun x => F x ∨ G x)+mass n (fun x => F x ∧ G x)=
      mass n F+mass n G by exact this (sectionAt A false) (sectionAt A true)
  clear A
  induction n with
  | zero =>
    intro F G
    by_cases f : F [] <;> by_cases g : G [] <;> simp [mass,f,g]
  | succ n ih =>
    intro F G
    have f := ih (sectionAt F false) (sectionAt G false)
    have g := ih (sectionAt F true) (sectionAt G true)
    simp only [mass]
    rw [Nat.add_add_add_comm]
    conv => rhs; rw [Nat.add_add_add_comm]
    exact congr (congrArg Nat.add f) g

theorem Small.drop (h : Small A (n+1) k) : Small (either A) n k := by
  intro m l p f
  apply h (false::m) (by simp [l]) (by simpa [pop] using p)
  intro v e
  obtain ⟨w,q,r,s⟩ := f v (by simpa [pop] using e)
  rcases r with r|r
  · exact ⟨false::w,by simp [q],r,s⟩
  exact ⟨true::w,by simp [q],r,s⟩

theorem Small.keep (h : Small A (n+1) (k+1)) : Small (both A) n k := by
  intro m l p f
  apply h (true::m) (by simp [l]) (by simpa [pop] using p)
  intro v e
  cases v with
  | nil => simp [pop] at e
  | cons b v =>
    obtain ⟨w,q,r,s⟩ := f v (by simpa [pop] using e)
    refine ⟨b::w,by simp [q],?_,by rw [pick,s]⟩
    cases b
    · exact r.1
    exact r.2

theorem massMono (n : Nat) (h : ∀ w,A w → B w) : mass n A≤mass n B := by
  induction n generalizing A B with
  | zero =>
    by_cases f : A []
    · simp [mass,f,h _ f]
    simp [mass,f]
  | succ n ih =>
    rw [mass,mass]
    exact Nat.add_le_add (ih (fun _ => h _)) (ih (fun _ => h _))

theorem extra (n : Nat) (h : ∀ w,A w → B w) (w : Word)
    (l : w.length=n) (old : ¬A w) (new : B w) : mass n A<mass n B := by
  induction n generalizing A B w with
  | zero =>
    have e : w=[] := List.length_eq_zero_iff.mp l
    subst w
    simp [mass,old,new]
  | succ n ih =>
    match w with
    | [] => contradiction
    | b::w =>
      rw [mass,mass]
      have a (b : Bool) : ∀ x,sectionAt A b x → sectionAt B b x := fun _ => h _
      have p := ih (a b) w (by simpa using l) old new
      cases b
      · exact Nat.add_lt_add_of_lt_of_le p (massMono _ (a true))
      exact Nat.add_lt_add_of_le_of_lt (massMono _ (a false)) p

theorem empty (h : Small A n 0) : mass n A=0 := by
  induction n generalizing A with
  | zero =>
    have e : ¬A [] := by
      intro a
      apply h [] rfl (by decide)
      intro w l
      have v : w=[] := List.length_eq_zero_iff.mp l
      exact ⟨[],rfl,a,v.symm⟩
    simp [mass,e]
  | succ n ih =>
    have e := ih h.drop
    have f : mass n (both A)≤mass n (either A) := massMono _ (fun _ p => Or.inl p.1)
    rw [←split_mass]
    omega

theorem weighted (h : Small A n k) : mass n A*4^n≤5^n*4^k := by
  induction n generalizing k A with
  | zero =>
    have p : 0<4^k := Nat.pow_pos (by decide)
    rw [mass,Nat.pow_zero,Nat.one_mul,Nat.mul_one]
    split <;> omega
  | succ n ih =>
    cases k with
    | zero => rw [empty h,Nat.zero_mul];exact Nat.zero_le _
    | succ k =>
      have a := ih h.drop
      have b := ih h.keep
      rw [←split_mass,Nat.pow_succ,Nat.pow_succ 5,Nat.pow_succ 4 k,
        ←Nat.mul_assoc,Nat.add_mul]
      rw [Nat.pow_succ,←Nat.mul_assoc] at a
      rw [Nat.mul_right_comm (5^n) 5,←Nat.mul_assoc]
      omega

def image (x : Nat → Word) (r : Nat) : Family := fun w => ∃ i<r, x i=w

theorem many {x : Nat → Word} {r : Nat} (l : ∀ i<r,(x i).length=n)
    (inj : ∀ i j, i<j → j<r → x i≠x j) : r≤mass n (image x r) := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have a := ih (fun i e => l i (by omega)) (fun i j u v => inj i j u (by omega))
    have b : mass n (image x r)<mass n (image x (r+1)) := by
      refine extra _ (fun w ⟨i,e,q⟩ => ⟨i,by omega,q⟩) (x r) (l _ (by omega)) ?_
        ⟨r,by omega,rfl⟩
      rintro ⟨i,u,g⟩
      exact inj i r u (by omega) g
    omega

theorem independent {x : Nat → Word} (k : Nat) (pos : 0<k)
    (l : ∀ i<2^(6*k),(x i).length=12*k)
    (inj : ∀ i j, i<j → j<2^(6*k) → x i≠x j) :
    ∃ m, m.length=12*k ∧ k≤pop m ∧ Full (image x (2^(6*k))) m := by
  apply Classical.byContradiction
  intro e
  have h : Small (image x (2^(6*k))) (12*k) k := fun m u v w => e ⟨m,u,v,w⟩
  have a := Nat.le_trans (Nat.mul_le_mul_right _ (many l inj)) (weighted h)
  rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow,←Nat.mul_pow] at a
  exact (Nat.not_lt_of_ge a) (Nat.pow_lt_pow_left (by decide) (by omega))

end Rule30.RingChoice
