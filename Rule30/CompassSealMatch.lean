import Rule30.CompassBellSignal

/-!
Two one-way positions on a candidate word u ++ v. The fast
position checks that the word begins with the initial tape, then
matches a block per bit read by the slow position in u. Abort if
the two positions coincide before a slow read. No tape is built.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Seal

open Pulse (Word)
open Plan (Target)
open Bell (emit)

def matchBlock (b x : Word) := x.take b.length == b

def scan (p : Target) (v : Word) : Nat → Word → Word → Bool
  | _, [], t => t.isEmpty
  | j, b::u, t =>
    let w := emit p j b
    (t.length != (b::u).length+v.length) && matchBlock w t &&
      scan p v (j+1) u (t.drop w.length)

def check (p : Target) (j : Nat) (w u v : Word) :=
  matchBlock w (u++v) && scan p v j u ((u++v).drop w.length)

variable {p : Target} {w u v t : Word} {j : Nat} {b : Bool}

theorem remove (b x : Word) (f : Word → Bool) :
    (matchBlock b x && f (x.drop b.length))=true ↔
    ∃ t, x=b++t ∧ f t=true := by
  rw [matchBlock,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨e,g⟩
    have y := (List.take_append_drop b.length x).symm
    rw [e] at y
    exact ⟨_,y,g⟩
  rintro ⟨t,rfl,h⟩
  exact ⟨by simp,by simpa⟩

theorem first :
    check p j w u v=true ↔ ∃ t, u++v=w++t ∧ scan p v j u t=true :=
  remove _ _ _

theorem next :
    scan p v j (b::u) t=true ↔
      t.length≠(b::u).length+v.length ∧
      ∃ z, t=emit p j b++z ∧ scan p v (j+1) u z=true := by
  rw [scan,Bool.and_assoc,Bool.and_eq_true,bne_iff_ne,remove]

theorem empty : check p j w [] v=true ↔ w=v := by
  rw [first]
  simp [scan];exact eq_comm

theorem peel : check p j w (b::u) v=true ↔
    ∃ z, w=b::z ∧ check p (j+1) (z++emit p j b) u v=true := by
  rw [first]
  constructor
  · rintro ⟨t,eq,h⟩
    obtain ⟨ne,k,rfl,g⟩ := next.mp h
    cases w with
    | nil =>
      rw [List.nil_append] at eq
      exact False.elim (ne (by rw [←eq,List.length_append]))
    | cons a w =>
      rw [List.cons_append,List.cons_append] at eq
      obtain ⟨rfl,eq1⟩ := List.cons.inj eq
      exact ⟨w,rfl,first.mpr ⟨k,by rw [List.append_assoc,eq1],g⟩⟩
  rintro ⟨z,rfl,f⟩
  obtain ⟨t,e,g⟩ := first.mp f
  refine ⟨emit p j b++t,?_,next.mpr ⟨?_,t,rfl,g⟩⟩
  · rw [List.cons_append,List.cons_append,e,List.append_assoc]
  have := congrArg List.length e
  simp only [List.length_append,List.length_cons] at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Seal
