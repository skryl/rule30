import Rule30.CopperGuardCode

/-!
The code is comma-free. Seeing any complete letter identifies a true
letter boundary even after a partial pop, without a phase input.
This claim concerns the logical tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Siren (Cell Tape)

def sees (w : Word) (i : Nat) (a : Cell) := (w.drop i).take 4=letter a

def Has (w : Word) (a : Cell) := ∃ i, sees w i a

theorem discard (a : Cell) (u : Tape) (i : Nat) :
    (render (a::u)).drop (4+i)=(render u).drop i := by
  cases a <;> rw [Nat.add_comm] <;> rfl

theorem letterAt (a b : Cell) (u : Tape) :
    sees (render (a::u)) 0 b ↔ b=a := by
  cases a <;> cases b <;> simp [sees,render,letter,flag,eq_comm]

theorem crossing (a b : Cell) (u : Tape) (d : Nat) (g : 0<d) (h : d<4) :
    ¬sees (render (a::u)) d b := by
  rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl <;>
    rcases u with _|⟨_|(_|_),v⟩ <;> rcases a with _|(_|_) <;>
    rcases b with _|c <;> intro e <;> cases e

theorem aligned (u : Tape) (i : Nat) (b : Cell) :
    sees (render u) i b ↔ ∃ j, i=4*j ∧ u[j]?=some b := by
  induction u generalizing i with
  | nil => cases b <;> simp [sees,render,letter,flag]
  | cons a u ih =>
    by_cases e : i=0
    · subst i
      rw [letterAt]
      constructor
      · rintro rfl; exact ⟨0,rfl,rfl⟩
      rintro ⟨j,l,g⟩
      have : j=0 := by omega
      simpa [this,eq_comm] using g
    by_cases h : i<4
    · refine iff_of_false (crossing a b u i (by omega) h) ?_
      rintro ⟨j,l,_⟩
      omega
    have m : sees (render (a::u)) i b ↔ sees (render u) (i-4) b := by
      rw [sees,sees,←discard a u (i-4),Nat.add_sub_of_le (by omega)]
    rw [m,ih]
    constructor
    · rintro ⟨j,l,g⟩
      exact ⟨j+1,by omega,g⟩
    rintro ⟨j,l,g⟩
    cases j with
    | zero => omega
    | succ j => exact ⟨j,by omega,g⟩

theorem complete (u : Tape) (b : Cell) :
    Has (render u) b ↔ b∈u := by
  simp only [Has,aligned,List.mem_iff_getElem?]
  constructor
  · rintro ⟨_,j,_,g⟩;exact ⟨j,g⟩
  rintro ⟨j,g⟩;exact ⟨_,j,rfl,g⟩

theorem tail (a : Cell) (u : Tape) (b : Cell) (d : Nat) (g : 0<d) (h : d<4) :
    Has ((render (a::u)).drop d) b ↔ b∈u := by
  constructor
  · rintro ⟨i,v⟩
    rw [sees,List.drop_drop] at v
    obtain ⟨j,k,q⟩ := (aligned (a::u) (d+i) b).mp v
    cases j with
    | zero => omega
    | succ j => exact List.mem_iff_getElem?.mpr ⟨j,q⟩
  intro e
  obtain ⟨i,v⟩ := (complete u b).mpr e
  refine ⟨4+i-d,?_⟩
  rw [sees,List.drop_drop,Nat.add_sub_of_le (by omega),discard]
  exact v

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
