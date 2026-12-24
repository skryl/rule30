import Rule30.TwoProbeWallControl

/-! Positive finite routes and exact stopping under the projection. -/
namespace Rule30.Two.ProbeWall
set_option Elab.async false

variable {α Q : Type} {f : α → Option α} {a b c : α} {k : Nat}

inductive Path (f : α → Option α) : α → α → Prop
  | single {a b} : f a = some b → Path f a b
  | append {a b c} : Path f a b → Path f b c → Path f a c

def Ends (f : α → Option α) : Nat → α → Prop
  | 0,a => f a=none
  | k+1,a => ∃ b, f a=some b ∧ Ends f k b

def Stops (f : α → Option α) (a : α) := ∃ k, Ends f k a

theorem Path.prepend (h : Path f a b) (e : Stops f b) : Stops f a := by
  induction h with
  | single g =>
    obtain ⟨n,h⟩ := e
    exact ⟨n+1,_,g,h⟩
  | append _ _ i j => exact i (j e)

theorem Path.sooner (h : Path f a b) (e : Ends f k a) :
    ∃ l, l<k ∧ Ends f l b := by
  induction h generalizing k with
  | single g =>
    cases k with
    | zero => rw [Ends,g] at e; contradiction
    | succ k =>
      rw [Ends,g] at e
      obtain ⟨v,d,e⟩ := e
      cases d
      exact ⟨k,by omega,e⟩
  | append _ _ i j =>
    obtain ⟨l,u,r⟩ := i e
    obtain ⟨m,v,t⟩ := j r
    exact ⟨m,by omega,t⟩

theorem exactView (p : Q → Instr Q) (n : Nat) (s : State Q) (i : Nat) :
    Ends (walk p n) i s ↔ Ends (next p) i (view n s) := by
  induction i generalizing s with
  | zero =>
    rw [Ends,Ends,←projection]
    cases walk p n s <;> simp
  | succ i ih =>
    rw [Ends,Ends,←projection]
    cases walk p n s with
    | none => simp
    | some u => simp [ih u]

end Rule30.Two.ProbeWall
