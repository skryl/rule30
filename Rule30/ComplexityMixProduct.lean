import Rule30.ComplexityMixCover
import Rule30.ComplexityParityWalk

/-!
Bridge the iterated masked vector calculation and the divide-and-conquer
path counting program. The two expansions use opposite summation orders.
-/
namespace Rule30.Complexity.Uniform.Mix
set_option maxHeartbeats 4000000
set_option maxRecDepth 7800
set_option Elab.async false
variable {α β γ : Type} {n b : Nat}

open Parity (low low_add low_mul ways Link)

theorem distribute (f g : α → Bool) (xs : List α) :
    parity (fun i=>f i ^^ g i) xs=(parity f xs ^^ parity g xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [parity,ih]
    exact (show ∀a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

theorem factor (f : α → Bool) (xs : List α) (x : Bool) :
    (x && parity f xs)=parity (fun i=>x && f i) xs := by
  induction xs with
  | nil => cases x <;> rfl
  | cons i xs ih =>
    rw [parity,parity,←ih]
    cases x <;> simp

theorem zeros (xs : List α) : parity (fun _=>false) xs=false := by
  induction xs <;> simp [parity, *]

theorem exchange (f : α → β → Bool) (xs : List α) (ys : List β) :
    parity (fun i=>parity (f i) ys) xs=parity (fun j=>parity (fun i=>f i j) xs) ys := by
  induction xs with
  | nil =>
    simp only [parity,zeros]
  | cons i xs ih =>
    simp only [parity,ih]
    exact (distribute (f i) (fun j=>parity (fun k=>f k j) xs) ys).symm

theorem bottom (f : α → Nat) (xs : List α) :
    low (xs.map f).sum=parity (fun i=>low (f i)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.map_cons,List.sum_cons,low_add,ih,parity]

theorem one [DecidableEq α] (x : α) (f : α → Bool) (xs : List α) (h : xs.Nodup) :
    parity (fun i=>decide (i=x) && f i) xs = if x∈xs then f x else false := by
  induction xs with
  | nil => simp [parity]
  | cons i xs ih =>
    rw [parity,ih (List.nodup_cons.mp h).2]
    by_cases e : i=x
    · subst i
      simp [(List.nodup_cons.mp h).1]
    simp [e,Ne.symm e]

def combine (g : Link n → Bool) (d t : Nat)
    (a : Fin n → Bool) (z : Fin n) :=
  parity (fun i=>a i && low (ways g d t i z)) (List.finRange n)

theorem double (g : Link n → Bool) (d t : Nat)
    (a : Fin n → Bool) (z : Fin n) :
    combine g (d+1) t a z=combine g d (t+2^d) (combine g d t a) z := by
  unfold combine
  simp only [ways,bottom,low_mul,factor]
  rw [exchange]
  apply same
  intro j _
  rw [Bool.and_comm,factor]
  apply same
  intro i _
  exact (show ∀x y z : Bool,(x && (y && z))=(z && (x && y)) by decide) _ _ _

def matrix (g : Graph n) (m : Trial n b) : Link (n*b) → Bool :=
  fun (t,i,j)=>allowed g (home i) (home j) && m t (lane j) i

theorem first (g : Graph n) (m : Trial n b) (t : Nat) (a : Vector n b) (z : Node n b) :
    combine (matrix g m) 0 t a z=spread g (m t) a z := by
  apply same
  intro j _
  change (a j && low (ways _ 0 _ _ _))=((a j && allowed g (home j) (home z)) && m t (lane z) j)
  rw [ways,matrix]
  cases a j <;> cases allowed g (home j) (home z) <;> cases m t (lane z) j <;> rfl

theorem layers (g : Graph n) (m : Trial n b) (s : Node n b) (d t : Nat) :
    wave g m s (t+2^d)=combine (matrix g m) d t (wave g m s t) := by
  induction d generalizing t with
  | zero =>
    rw [Nat.pow_zero,wave]
    exact funext fun j=>(first g m t _ j).symm
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc,ih (t+2^d),ih t]
    exact funext fun j=>(double _ _ _ _ j).symm

theorem paths (g : Graph n) (m : Trial n b) (s j : Node n b) (d : Nat) :
    wave g m s (2^d) j=low (ways (matrix g m) d 0 s j) := by
  have w := layers g m s d 0
  rw [Nat.zero_add,wave] at w
  rw [w,combine]
  exact (one s (fun i=>low (ways (matrix g m) d 0 i j)) (List.finRange _) (distinct _)).trans
    (if_pos (allFin s))

end Rule30.Complexity.Uniform.Mix
