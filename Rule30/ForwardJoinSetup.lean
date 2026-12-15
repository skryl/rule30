import Rule30.ForwardJoinScan

/-!
The survey and alignment interval cannot signal. The survey's
first read moves the rear pair west on the first tick. Once it
has moved, it cannot revisit the waiting front pair.
-/
namespace Rule30.ForwardJoin
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (data code budget)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk start coast)
open ForwardRhythm (Load Read Prime)
open ForwardLocal (now)

inductive Survey (d : Nat) : Desk → Int → Prop
  | current {a i e} : Read d a i e → Scan d a e 0 → Survey d a i
  | next {a i e b} : Read d a i e → e.bit=some b → Survey d (e.out d) e.clock → Survey d a i

def Setup (d : Nat) (x : Row) :=
  let a := start d x
  Header d x ∨ Survey d a (8*budget d 1) ∨
    ∃ t z i j u, Prime d a t z i j ∧ now d z.pose≤u ∧ u≤now d (coast d a t) ∧
      cross u 0 z.pose.lag (frame x u (-2))

variable {d : Nat} {a : Desk} {i : Int}

theorem survey (h : Ready a) : ¬Survey d a i := by
  intro g
  induction g with
  | current r k => exact (left r h).2 k
  | next r _ _ ih => exact ih (Or.inl (left r h).1)

theorem hold {z x y j} (k : Load d a i x z j y) (h : Ready a) : 0<z.pose.lag := by
  induction k with
  | done r _ _ => exact (left r h).1
  | next r _ _ _ ih => exact ih (Or.inl (left r h).1)

theorem setup (p : Program) (w : Word) : ¬Setup (data p).length ((code p).row w) := by
  intro r
  rcases r with h|h|⟨_,_,_,_,_,k,_,_,l⟩
  · exact safe p w h
  · exact survey (safeStart p w) h
  obtain ⟨_,_,_,_,_,_,g,_⟩ := k
  have v := hold g (safeStart p w)
  have m := (crosses.mp l).1
  omega

end Rule30.ForwardJoin
