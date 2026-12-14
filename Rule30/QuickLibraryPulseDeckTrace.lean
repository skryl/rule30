import Rule30.QuickLibraryPulseTrace

/-!
A faster form of the finite prefix check for wider sets.
A bitmap detects duplicate high fragments when the low bits agree.
Values with different low bits are kept unconditionally.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Deck.Trace
open Packet Plan.Packed
open Pulse.Trace (view Test add)

def collect (n a : Nat) : List Nat → Nat × List Nat
  | [] => (0,[])
  | x::xs =>
    let p := collect n a xs
    if x%2^n=a then
      if p.1.testBit (x >>> n) then p
      else (p.1 ||| 2^(x >>> n),x::p.2)
    else (p.1,x::p.2)

def raw (w : Nat) : List Nat → List Nat
  | [] => []
  | x::xs =>
    (update 1 x % 2^(w-1)) :: (update 1 (x+2^w) % 2^(w-1)) :: raw w xs

def branch (w : Nat) (xs : List Nat) :=
  let values := raw w xs
  let n := w-11
  (collect n (values.headD 0 % 2^n) values).2

variable {w x y n k i : Nat} {xs : List Nat}

private theorem member : y ∈ add x xs ↔ y=x ∨ y ∈ xs := by
  unfold add
  split
  · rename_i h
    exact ⟨.inr,fun q => q.elim (fun e => e.symm ▸ List.contains_iff_mem.mp h) id⟩
  simp

private theorem exact_key (a : Nat) (v : x%2^n=a) (u : y%2^n=a)
    (key : x >>> n = y >>> n) : x=y := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at key
  have p := Nat.mod_add_div x (2^n)
  have q := Nat.mod_add_div y (2^n)
  rw [v,key] at p
  rw [u] at q
  exact p.symm.trans q

private theorem found (a : Nat) (u : y%2^n=a)
    (h : (collect n a xs).1.testBit (y >>> n)=true) : y ∈ (collect n a xs).2 := by
  induction xs with
  | nil => simp [collect] at h
  | cons z zs ih =>
    rw [collect] at h ⊢
    by_cases v : z%2^n=a
    · rw [if_pos v] at h ⊢
      by_cases w : (collect n a zs).1.testBit (z >>> n)=true
      · rw [if_pos w] at h ⊢
        exact ih h
      rw [if_neg w] at h ⊢
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
      exact List.mem_cons.mpr (h.elim (fun e => .inr (ih e))
        (fun e => .inl (exact_key a u v (by first | exact e | exact e.symm))))
    rw [if_neg v] at h ⊢
    exact List.mem_cons.mpr (.inr (ih h))

private theorem included (h : y ∈ xs) (n a : Nat) : y ∈ (collect n a xs).2 := by
  induction xs with
  | nil => simp at h
  | cons z zs ih =>
    rw [collect]
    split
    · rename_i low
      split
      · rename_i high
        rcases List.mem_cons.mp h with rfl|m
        · exact found a low high
        exact ih m
      exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right ih)
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right ih)

private theorem covers (h : y ∈ Pulse.Trace.branch w xs) : y ∈ raw w xs := by
  induction xs with
  | nil => exact h
  | cons z zs ih =>
    rw [Pulse.Trace.branch,member,member] at h
    rw [raw,List.mem_cons,List.mem_cons]
    exact h.imp_right (fun a => a.imp_right ih)

theorem extend (h : x % 2^w ∈ xs) :
    update 1 x % 2^(w-1) ∈ branch w xs :=
  included (covers (Pulse.Trace.extend h)) _ _

def accepts (pick test : Test) (k w : Nat) (xs : List Nat) : Nat → Bool
  | 0 => (xs.filter (pick k)).all (test k)
  | n+1 =>
    let current := xs.filter (pick k)
    current.all (test k) && accepts pick test (k+1) (w-1) (branch w current) n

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

end Rule30.Quick.Seven.Library.Pulse.Deck.Trace
