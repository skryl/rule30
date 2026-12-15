import Rule30.TwoSixValveNorTruth

/-!
Emit a vector of formulas in order. A fresh output tap is
reserved for every bit. Later writes preserve all preceding
inputs and outputs regardless of which truth values occur.
-/
namespace Rule30.Two.Six.Valve.Nor.Block
open Ray.Field (Board Calibrated)

def limit (i : Nat) (f : Nat → Form) : Nat → Nat
  | 0 => i
  | n+1 => limit i f n+(f n).width

def slot (i : Nat) (f : Nat → Form) (n : Nat) := (f n).wire (limit i f n)

structure Safe (r i : Nat) (f : Nat → Form) (n : Nat) : Prop where
  ref : r<i
  source : ∀ j, j<n → (f j).Safe i
  root : ∀ j, j<n → ∃ x y, f j=.gate x y

inductive Run (s : Board) (r i : Nat) (f : Nat → Form) (a : Nat) : Nat → Nat → Prop where
  | nil : Run s r i f a 0 a
  | more {n t b} :
      Run s r i f a n t → Form.Run s r (f n) (limit i f n) t b → Run s r i f a (n+1) b

structure Result (s : Board) (r i : Nat) (f : Nat → Form) (a n b : Nat) : Prop where
  old : ∀ j, j<i → bit s b r j=bit s a r j
  out : ∀ j, j<n → bit s b r (slot i f j)=Form.eval (bit s a r) (f j)
  time : a+n≤b

variable {s : Board} {r i a n b c j : Nat} {f : Nat → Form}

theorem mono (i : Nat) (f : Nat → Form) (p : j≤n) :
    limit i f j≤limit i f n := by
  induction p with
  | refl => exact Nat.le_refl _
  | @step n _ ih => exact Nat.le_trans ih (Nat.le_add_right (limit i f n) (f n).width)

theorem lower (i : Nat) (f : Nat → Form) (n : Nat) : i≤limit i f n :=
  mono i f (Nat.zero_le n)

theorem Safe.truncate (h : Safe r i f (n+1)) : Safe r i f n :=
  ⟨h.ref,fun j l => h.source j (by omega),fun j l => h.root j (by omega)⟩

theorem Safe.position (h : Safe r i f n) (l : j<n) :
    i<slot i f j ∧ slot i f j<limit i f n := by
  have x := lower i f j
  have u := mono i f (show j+1≤n from l)
  obtain ⟨p,q,e⟩ := h.root j l
  rw [limit,e,Form.width] at u
  rw [slot,e,Form.wire]
  omega

theorem execute (h : Calibrated s) (g : Safe r i f n) (a : Nat) :
    ∃ b, Run s r i f a n b := by
  induction n with
  | zero => exact ⟨_,.nil⟩
  | succ n ih =>
    obtain ⟨t,x⟩ := ih g.truncate
    have y := lower i f n
    obtain ⟨b,z⟩ := Form.run h (Nat.lt_of_lt_of_le g.ref y)
      ((g.source n (by omega)).up y) t
    exact ⟨_,.more x z⟩

theorem Run.unique (g : Run s r i f a n b) (h : Run s r i f a n c) : b=c := by
  induction g generalizing c with
  | nil => cases h;rfl
  | more _ t ih =>
    cases h with
    | more x y =>
      rw [←ih x] at y
      exact t.unique y

theorem Run.result (h : Calibrated s) (g : Safe r i f n) (e : Run s r i f a n b) :
    Result s r i f a n b := by
  induction e with
  | nil => exact ⟨fun _ _ => rfl,fun _ h => by omega,Nat.le_refl _⟩
  | @more n t b _ y ih =>
    have p := ih g.truncate
    have l := lower i f n
    have m := g.source n (by omega)
    have q := y.result h (Nat.lt_of_lt_of_le g.ref l) (m.up l)
    refine ⟨fun j u => (q.old j (by omega)).trans (p.old j u),?_,?_⟩
    · intro j u
      rcases Nat.eq_or_lt_of_le (show j≤n by omega) with rfl|w
      · exact q.out.trans (m.ext p.old)
      exact (q.old _ (g.truncate.position w).2).trans (p.out j w)
    have x := q.time
    have a0 := p.time
    obtain ⟨_,_,v⟩ := g.root n (by omega)
    rw [v,Form.width] at x
    omega

end Rule30.Two.Six.Valve.Nor.Block
