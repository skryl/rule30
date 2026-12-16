import Rule30.ForwardLoomTandemBeat

/-! An 18-tick return of a stored bit with arbitrary eastern
continuation. The same motion supports repeated writes at a
fixed station. An ordinary group occupies three returns. -/
namespace Rule30.ForwardLoom.Cycle
open Seam Watched Watched.Control

abbrev Set15 := List Nat
def low (S : Set15) (x : Nat) := x%32768∈S
def transfer (a b : Set15) (c : Bool) := a.all fun v =>
  (c || !v.testBit 0) && b.contains (tick c v%32768) &&
    b.contains (tick c (v+32768)%32768)

def check : Set15 → Word → List Set15 → Set15 → Bool
  | a,[c],[],b => transfer a b c
  | a,c::w,d::v,b => transfer a d c && check d w v b
  | _,_,_,_ => false

def Walk (a : Set15) (w : Word) (b : Set15) :=
  ∀{x},low a x → Recall.Clean w x ∧ low b (Store.feed w x)

theorem send {a b : Set15} {x : Nat} {c : Bool} (f : transfer a b c=true) (h : low a x) :
    low b (tick c x) ∧ (c=false → x.testBit 0=false) := by
  obtain ⟨u,v,w⟩ : (c=true ∨ (x%32768).testBit 0=false) ∧
      tick c (x%32768)%32768∈b ∧ tick c (x%32768+32768)%32768∈b := by
    have m := List.all_eq_true.mp f _ h
    simpa only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.contains_iff_mem,and_assoc] using m
  constructor
  · rw [low,show 32768=2^15 by decide,((initial x 16).tick c).clip]
    rcases (show x%2^16=x%32768 ∨ x%2^16=x%32768+32768 by omega) with r|r
    · rw [r];exact v
    rw [r];exact w
  intro r
  rw [initial x 15 0 (by decide)]
  exact u.resolve_left (by simp [r])

theorem follows {a b : Set15} {w : Word} (v : List Set15)
    (f : check a w v b=true) : Walk a w b := by
  intro x h
  induction w generalizing a v x with
  | nil => simp [check] at f
  | cons c w ih =>
    cases v with
    | nil =>
      cases w
      · rw [check] at f
        obtain ⟨e,g⟩ := send f h
        exact ⟨⟨g,True.intro⟩,e⟩
      simp [check] at f
    | cons d v =>
      rw [check,Bool.and_eq_true] at f
      obtain ⟨u,j⟩ := send f.1 h
      have l := ih v f.2 u
      exact ⟨⟨j,l.1⟩,l.2⟩

end Rule30.ForwardLoom.Cycle
