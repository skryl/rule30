import Rule30.CompassBellCrestTempoFieldCarryPealEncoding

/-! The raw loss, first live mark, first stationary report and
the source command have fixed offsets and explicit dates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
open Pulse (Word)
open Recur


variable {w : Word} {n : Nat}

def passed (i : Nat) :=
  64*(i/3)+(if i%3=0 then 0 else if i%3=1 then 32 else 48)
def stamp (m n : Nat) := 288*m+473+64*n

theorem Start.step (h : Start w n) (i : Nat) (g : i<atTurn n) :
    passed (i+1)=passed i+Chime.lengthAt (deck w) i := by
  have l := h.index
  have p : (deck w).drop i≠[] := by
    intro e
    have z := List.length_drop (l:=deck w) (i:=i)
    rw [e,List.length_nil] at z
    omega
  rw [Chime.lengthAt,Chime.span,if_neg p,←Chime.menu,h.before _ g,ticked]
  have q : (Tag.piece (Chime.tick i)).length=if i%3=0 then 32 else 16 := by
    by_cases a : i%3=0 <;> rw [Chime.tick] <;> simp only [a,decide_eq_true_eq,
      decide_true,decide_false,↓reduceIte] <;> first | rfl | split <;> simp_all
  rw [q]
  unfold passed
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem Start.spent (h : Start w n) (i : Nat) (g : i≤atTurn n) :
    Chime.date (deck w) i=Tag.begin (deck w)+passed i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Chime.date,ih (by omega),h.step _ g,Nat.add_assoc]

theorem Start.stamp (h : Start w n) : command w n=Peal.stamp w.length n := by
  rw [command,h.spent _ (by omega),Tag.begin,Tag.first,Tag.second,size,passed,
    if_neg (by unfold atTurn;omega),if_neg (by unfold atTurn;omega)]
  unfold Peal.stamp atTurn
  omega

theorem Start.dates (h : Start w n) (d : Nat) :
    initialMark w (Peal.stamp w.length n) ∧ firstLoss (fixed w d) (onset n) ∧
      run (fixed w d) (onset n+8299) (-1066)=true ∧ report (fixed w d) (onset n+47717) := by
  rw [←h.stamp,←(timing n).1,←(timing n).2.1]
  exact ⟨h.source,h.exact d⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
