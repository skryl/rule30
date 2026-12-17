import Rule30.TrackFlagSlateRows

/-! A terminating computation fits in arbitrarily large square
rectangles. All rows following the first empty row are zero. -/
namespace Rule30.TrackFlag.Slate
open Rotor.Front.Pair.Compass
open Queue (body)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program} {s : State p} {n m t x y : Nat}

theorem splice (a : x<radix n) (b : y<radix n^m) :
    let z := x+radix n*y
    z<radix n^(m+1) ∧ z%radix n=x ∧ z/radix n=y := by
  have g := Nat.mul_le_mul_left (radix n) (show y+1≤radix n^m by omega)
  rw [Nat.mul_succ] at g
  simp only [Nat.pow_succ,Nat.mul_comm (radix n^m),Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt a,Nat.add_mul_div_left _ _ (room n),Nat.div_eq_of_lt a]
  exact ⟨by omega,trivial,Nat.zero_add _⟩

theorem zeros (a : clean s) (n m : Nat) : clean (rolls m n s 0) := by
  induction m generalizing s with
  | zero => exact a
  | succ m ih =>
    rw [rolls,Nat.zero_mod,Nat.zero_div,Nat.zero_mod]
    exact ih ((checked s (w:=[]) (Nat.zero_le n) (room n)).2.mpr ⟨a,rfl⟩)

theorem witness {c : CTS.Config p} (h : CTS.halted (iterateSource CTS.next c t)) :
    ∃b,∀n m,b≤n → t≤m → ∀s : State p,clean s → s.phase=c.phase →
      ∃x,x<radix n^m ∧ x%radix n=body c.tape ∧ clean (rolls m n s x) := by
  induction t generalizing c with
  | zero =>
    refine ⟨0,?_⟩
    intro n m _ _ s a _
    change c.tape=[] at h
    exact ⟨0,Nat.pow_pos (room n),by rw [h,Nat.zero_mod];rfl,zeros a n m⟩
  | succ t ih =>
    rw [iterateSource] at h
    obtain ⟨b,q⟩ := ih h
    refine ⟨b+c.tape.length+(CTS.next c).tape.length,?_⟩
    intro n m l d s a f
    cases m with
    | zero => omega
    | succ m =>
      let y := body (CTS.next c).tape
      let u := body c.tape
      have z : u<radix n := fits.mpr (by omega)
      have v : y<radix n := fits.mpr (by omega)
      have w := checked s (w:=c.tape) (by omega : c.tape.length≤n) v
      rw [f] at w
      obtain ⟨x,k,r,g⟩ := q n m (by omega) (by omega) (row n s u y)
        (w.2.mpr ⟨a,rfl⟩) w.1
      obtain ⟨i,j,o⟩ := splice z k
      refine ⟨u+radix n*x,i,j,?_⟩
      rwa [rolls,j,o,r]

def accepts (p : CTS.Program) (n x : Nat) := clean (rolls n n (init p) x)

theorem square (p : CTS.Program) (w : Word) (f : x%radix n=body w) (l : x<radix n^n)
    (h : accepts p n x) : Halts CTS.next CTS.halted (CTS.initial p w) :=
  ⟨n,sound (s:=init p) rfl f l h⟩

theorem squares (p : CTS.Program) (w : Word) (h : Halts CTS.next CTS.halted (CTS.initial p w)) :
    ∃b,∀n,b≤n → ∃x,x<radix n^n ∧ x%radix n=body w ∧ accepts p n x := by
  obtain ⟨t,a⟩ := h
  obtain ⟨b,q⟩ := witness a
  exact ⟨b+t,fun n l => q n n (by omega) (by omega) (init p) ⟨rfl,rfl⟩ rfl⟩

end Rule30.TrackFlag.Slate
