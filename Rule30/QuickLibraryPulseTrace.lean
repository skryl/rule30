import Rule30.QuickLibraryPulse

/-!
Finite prefix propagation in the right-moving coordinates. At each
tick one extra input bit accounts for both extensions of the known
prefix. Merging equal outputs and forgetting one site on the right
is safe for every further suffix. A predicate can split a calculation
on the value actually read at an intermediate tick.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Trace
open Packet Plan.Packed

def add (x : Nat) (xs : List Nat) := if xs.contains x then xs else x::xs

def branch (w : Nat) : List Nat → List Nat
  | [] => []
  | x::xs =>
    add (update 1 x % 2^(w-1))
      (add (update 1 (x+2^w) % 2^(w-1)) (branch w xs))

variable {w x y n k i : Nat} {xs : List Nat}

private theorem member : y ∈ add x xs ↔ y=x ∨ y ∈ xs := by
  unfold add
  split
  · rename_i h
    exact ⟨.inr,fun q => q.elim (fun e => e.symm ▸ List.contains_iff_mem.mp h) id⟩
  simp

private theorem included (h : x ∈ xs) (b : y=x ∨ y=x+2^w) :
    update 1 y % 2^(w-1) ∈ branch w xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.mem_cons] at h
    rw [branch,member,member]
    rcases h with rfl|e
    · rcases b with rfl|rfl
      · exact .inl rfl
      exact .inr (.inl rfl)
    exact .inr (.inr (ih e))

private theorem one_more (x w : Nat) :
    x % 2^(w+1) = x % 2^w ∨ x % 2^(w+1) = x % 2^w + 2^w := by
  rw [Nat.pow_succ]
  have h := Nat.mod_lt x (Nat.mul_pos (Nat.two_pow_pos w) (by decide : 0<2))
  have e : x%(2^w*2)%2^w=x%2^w := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)
  by_cases a : x%(2^w*2)<2^w
  · rw [Nat.mod_eq_of_lt a] at e
    exact .inl e
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
  exact .inr (by omega)

theorem extend (h : x % 2^w ∈ xs) :
    update 1 x % 2^(w-1) ∈ branch w xs := by
  have a := included h (one_more x w)
  have e : update 1 x % 2^(w-1) = update 1 (x % 2^(w+1)) % 2^(w-1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases b : i<w-1
    · simp [update,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
        show i<w+1 by omega,show 1+i<w+1 by omega,show 2+i<w+1 by omega]
    simp [Nat.testBit_mod_two_pow,b]
  exact e.symm ▸ a

abbrev Test := Nat → Nat → Bool

def accepts (pick test : Test) (k w : Nat) (xs : List Nat) : Nat → Bool
  | 0 => (xs.filter (pick k)).all (test k)
  | n+1 =>
    let current := xs.filter (pick k)
    current.all (test k) && accepts pick test (k+1) (w-1) (branch w current) n

def view (x w t : Nat) := evolve x t % 2^(w-t)

theorem bit {t : Nat} (h : i<w-t) (x : Nat) :
    (view x w t).testBit i=(evolve x t).testBit i := by
  simp [view,Nat.testBit_mod_two_pow,h]

theorem sound {pick test : Test} (h : x % 2^w ∈ xs)
    (ok : accepts pick test k w xs n=true)
    (path : ∀ j≤n, pick (k+j) (view x w j)=true)
    (hi : i≤n) : test (k+i) (view x w i)=true := by
  induction n generalizing x k w xs i with
  | zero =>
    rw [show i=0 by omega]
    rw [accepts] at ok
    exact List.all_eq_true.mp ok _ (List.mem_filter.mpr ⟨h,path 0 (by omega)⟩)
  | succ n ih =>
    rw [accepts,Bool.and_eq_true] at ok
    have here : x%2^w ∈ xs.filter (pick k) :=
      List.mem_filter.mpr ⟨h,path 0 (by omega)⟩
    cases i with
    | zero => exact List.all_eq_true.mp ok.1 _ here
    | succ i =>
      have e (j : Nat) : view x w (j+1)=view (update 1 x) (w-1) j := by
        rw [view,view,evolve,show w-(j+1)=w-1-j by omega]
      rw [e,show k+(i+1)=k+1+i by omega]
      apply ih (extend here) ok.2 _ (by omega)
      intro j hj
      rw [←e,show k+1+j=k+(j+1) by omega]
      exact path _ (by omega)

end Rule30.Quick.Seven.Library.Pulse.Trace
