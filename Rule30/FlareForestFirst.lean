import Rule30.FlareForestWires

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
open CTS (Program Config next halted initial)
set_option Elab.async false

open Mill (point base Station)
open Mill.Socket (bare)

def wired (p : Program) (w : Word) (i : Nat) :=
  i<w.length ∧ digit w i=true ∧ lasting p w.length (phase p i)=true

variable {p : Program} {w : Word} {a : Int} {i j : Nat}

theorem find (p : Program) (a : Nat) (f : Mask p) (w : Word) :
    sees p a f w=true ↔ ∃ i<w.length, digit w i=true ∧ f (phase p (a+i))=true := by
  induction w generalizing a with
  | nil => simp [sees]
  | cons b w ih =>
    rw [sees,Bool.or_eq_true,Bool.and_eq_true,ih]
    constructor
    · rintro (⟨u,v⟩|⟨i,h,u,v⟩)
      · exact ⟨0,Nat.succ_pos _,u,v⟩
      exact ⟨i+1,Nat.succ_lt_succ h,u,by rw [show a+(i+1)=a+1+i by omega];exact v⟩
    rintro ⟨_|i,h,u,v⟩
    · exact .inl ⟨u,v⟩
    right
    exact ⟨i,Nat.lt_of_succ_lt_succ h,u,by rw [show a+1+i=a+(i+1) by omega];exact v⟩

theorem picks (p : Program) (w : Word) : persistent p w=true ↔ ∃ i,wired p w i := by
  simp [persistent,find,wired]

theorem steady (l : a<last p w.length+20) (h : ∀ i,wired p w i → a≠control i) :
    row p w a=Intercept.board (allot p w.length) true a := by
  have q : wires p w a=false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,asking]
    rintro ⟨i,b,u,r⟩
    rw [pin] at r
    split at r
    · rename_i g;exact h i ⟨b,u,g⟩ r
    omega
  rw [row,field,if_pos l,q,Bool.or_false]

theorem passable (z : persistent p w=false) : Station (row p w) (allot p w.length) := by
  intro a l
  have q : ¬∃ i,wired p w i := by rw [←picks,z];decide
  rw [steady (by unfold last point;omega) (fun i b => False.elim (q ⟨i,b⟩))]
  exact Intercept.armed _ _ l

theorem earliest (z : persistent p w=true) :
    ∃ i,wired p w i ∧ ∀ j,wired p w j → i≤j := by
  obtain ⟨i,h⟩ := (picks p w).mp z
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases g : ∃ j,wired p w j ∧ j<i
    · obtain ⟨j,l,b⟩ := g
      exact ih j b l
    exact ⟨i,h,fun j l => Nat.le_of_not_lt fun b => g ⟨j,l,b⟩⟩

theorem westBare (h : wired p w i) (g : ∀ j,wired p w j → i≤j)
    (l : a<control i+3) (u : a≠control i) : row p w a=bare a := by
  have t := west p h.1
  have y : ∀ j,wired p w j → a≠control j := by
    intro j b
    have v := g j b
    unfold control point base at *
    omega
  rw [steady (by omega) y,Intercept.board,if_neg (by unfold last at t;omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
