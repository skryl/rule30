import Rule30.SuccinctComplexWindows

/-!
Every fixed finite-state scan admits a direct summary on one
repetition tree. For N states it is enough to inspect each copy
count up to N and modulo N factorial. This includes noninvertible
state updates and rejection states for malformed templates.
-/
namespace Rule30.Succinct.Complex.Summary
set_option Elab.async false
set_option maxHeartbeats 2300000

def common : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*common n

theorem positive (n : Nat) : 0<common n := by
  induction n with
  | zero => decide
  | succ n ih => rw [common];exact Nat.mul_pos (by omega) ih

theorem divisor (d n : Nat) (a : 0<d) (b : d≤n) : d ∣ common n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [common]
    by_cases z : d=n+1
    · subst d;exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

def clip (n k : Nat) := if k<n then k else n+(k-n)%common n

theorem bound (n k : Nat) : clip n k<n+common n := by
  have h := Nat.mod_lt (k-n) (positive n)
  unfold clip
  split <;> omega

variable {α : Type}

def times (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => times f n (f x)

theorem add (f : α → α) (m n : Nat) (x : α) :
    times f (m+n) x=times f n (times f m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add,times]
  | succ m ih => rw [Nat.succ_add,times,times,ih]

theorem cycle (f : α → α) (x : α) (k d : Nat) (h : times f d x=x) :
    times f (d*k) x=x := by
  induction k with
  | zero => rw [Nat.mul_zero,times]
  | succ k ih => rw [Nat.mul_succ,add,ih,h]

theorem periodic (u : List α) (a : ∀x,x∈u) (f : α → α) (x : α) :
    times f (common u.length) (times f u.length x)=times f u.length x := by
  have e : ∃i j, i<j ∧ j<u.length+1 ∧ times f i x=times f j x := by
    apply Classical.byContradiction
    intro h
    have g := Windows.capacity (u.length+1) u (fun i => times f i x) (fun _ _ => a _)
      (fun i j l r y => h ⟨i,j,l,r,y⟩)
    omega
  obtain ⟨i,j,p,q,r⟩ := e
  have y : times f (j-i) (times f i x)=times f i x := by
    rw [←add,Nat.add_sub_of_le (by omega),←r]
  obtain ⟨k,g⟩ := divisor (j-i) u.length (by omega) (by omega)
  have z := cycle f _ k _ y
  rw [←g] at z
  have d : u.length=i+(u.length-i) := by omega
  have w := congrArg (times f (u.length-i)) z
  rw [←add,←add,←add,←Nat.add_assoc,
    show i+common u.length+(u.length-i)=u.length+common u.length by omega,←d] at w
  rw [←add];exact w

theorem reduce (u : List α) (a : ∀x,x∈u) (f : α → α) (k : Nat) (x : α) :
    times f (clip u.length k) x=times f k x := by
  rw [clip]
  split
  · rfl
  have y := cycle f _ ((k-u.length)/common u.length) _ (periodic u a f x)
  have g := congrArg (times f ((k-u.length)%common u.length)) y
  have b := Nat.mod_add_div (k-u.length) (common u.length)
  rw [←add,←add,←add,←Nat.add_assoc,show u.length+common u.length*((k-u.length)/common u.length)+
    (k-u.length)%common u.length=k by omega] at g
  exact g.symm

def scan (n : Nat) (δ : α → Bool → α) : Word → α → α
  | .lit v => fun x => v.foldl δ x
  | .join u v => fun x => scan n δ v (scan n δ u x)
  | .copies k v => times (scan n δ v) (clip n k)

theorem loop (v : List Bool) (δ : α → Bool → α) (k : Nat) (x : α) :
    times (fun y => v.foldl δ y) k x=(List.replicate k v).flatten.foldl δ x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [times,List.replicate_succ,List.flatten_cons,List.foldl_append,ih]

theorem correct (u : List α) (a : ∀x,x∈u) (δ : α → Bool → α) (w : Word) :
    scan u.length δ w=fun x => w.expand.foldl δ x := by
  induction w with
  | lit v => rfl
  | join v z h g =>
    funext x
    rw [scan,h,g,Word.expand,List.foldl_append]
  | copies k v ih =>
    funext x
    rw [scan,ih,reduce _ a,loop,Word.expand]

end Rule30.Succinct.Complex.Summary
