import Rule30.BobbinLogicTailPrimeEpochSwitchStrip

/-! The final high bit delimits the finite word. An arbitrary payload
can thus end in any number of zeroes. Every tick preserves the delimiter
condition, and every bit of a normalized input is recoverable. -/
namespace Rule30.WriteChain.Strip

def Final (u : Bool) : Word → Prop
  | [] => u=true
  | x::w => Final x w

theorem Final.raw_high {u : Bool} {w : Word} (h : Final u w) (v : Bool) :
    Final v (raw u w) := by
  induction w generalizing u v with
  | nil => exact h
  | cons x w ih => exact ih h _

theorem Final.trim_high {w : Word} (h : Final true w) : Final true (trim w) := by
  induction w using cut.induct with
  | case1 w ih => exact ih h
  | case2 w e => rw [trim,cut.eq_2 _ e];exact h

theorem Final.next {w : Word} (h : Final true w) : Final true (tick w) :=
  (h.raw_high true).trim_high

theorem Final.always {w : Word} (h : Final true w) (t : Nat) :
    Final true (evolve w t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.next

theorem Final.last {x : Bool} {w : Word} (h : Final x w) :
    atBit (x::w) w.length=true := by
  induction w generalizing x with
  | nil => exact h
  | cons y w ih => exact ih h

theorem Final.eq {u v : Bool} {w y : Word} (a : Final u w) (b : Final v y)
    (h : ∀j,atBit w j=atBit y j) : w=y := by
  induction w generalizing u v y with
  | nil =>
    cases y with
    | nil => rfl
    | cons c y =>
      have l := Final.last (show Final c y from b)
      rw [←h,atBit] at l
      contradiction
  | cons c w ih =>
    cases y with
    | nil =>
      have l := Final.last (show Final c w from a)
      rw [h,atBit] at l
      contradiction
    | cons d y =>
      have e : c=d := h 0
      rw [e,ih (u:=c) (v:=d) a b fun j => h (j+1)]

theorem empty_above (w : Word) {j : Nat} (l : w.length≤j) : atBit w j=false := by
  induction w generalizing j with
  | nil => rfl
  | cons c w ih =>
    cases j with
    | zero => simp at l
    | succ j => exact ih (by simpa using l)

theorem normal.always {w : Word} (h : normal w) (t : Nat) :
    normal (evolve w t) := by
  cases t with
  | zero => exact h
  | succ t => exact clean _

theorem add (w : Word) (m n : Nat) : evolve w (m+n)=evolve (evolve w m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg tick ih

theorem retained {w y : Word} {t : Nat} (a : normal w) (b : normal y)
    (e : evolve w t=evolve y t) : w=y := by
  induction t with
  | zero => exact e
  | succ t ih => exact ih (injective (a.always t) (b.always t) e)

theorem atRaw (u : Bool) (w : Word) (j : Nat) :
    atBit (raw u w) j=localRule (atBit (u::w) j) (atBit w j) (atBit w (j+1)) := by
  induction w generalizing u j with
  | nil =>
    cases j with
    | zero => simp [raw,atBit,localRule]
    | succ j => rfl
  | cons x w ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih x j

theorem normal.miss {w : Word} (h : normal w) : atBit w 0≠false ∨ atBit w 1≠true := by
  cases w with
  | nil => exact Or.inr (by simp [atBit])
  | cons a w =>
    cases a with
    | true => exact Or.inl (by simp [atBit])
    | false =>
      cases w with
      | nil => exact Or.inr (by simp [atBit])
      | cons b w =>
        cases b with
        | false => exact Or.inr (by simp [atBit])
        | true =>
          have l := congrArg List.length (join w)
          have g : trim w=false::true::w := h
          rw [padSize,g,List.length_cons,List.length_cons] at l
          omega

end Rule30.WriteChain.Strip
