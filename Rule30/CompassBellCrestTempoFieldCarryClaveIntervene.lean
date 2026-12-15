import Rule30.CompassBellCrestTempoFieldCarryClaveStation

/-! Causal control trial at the raw marker. Change the first bit on site twenty and let ordinary Rule 30 act. All four marker bits switch. No earlier lag comparison changes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


def invert (x : Row) (j : Nat) (t : Nat) :=
  if t<stamp j then run x t else run (alter (run x (stamp j)) 20 true) (t-stamp j)

variable {w : Word} {i j t : Nat} {x : Row} {b : Bool}

theorem right (x : Row) : Rightmost (alter x 20 true) x 20 := by
  constructor
  · simp [alter]
  intro i l
  simp [alter,show i≠20 by omega]

theorem stable (x : Row) (l : t<tick j+i) :
    invert x j t i=run x t i := by
  rw [invert];split
  · rfl
  have a := ((right (run x (stamp j))).after (t-stamp j)).2 i (by unfold stamp at *;omega)
  rw [a,←run_add,show stamp j+(t-stamp j)=t by omega]

theorem switched (x : Row) (l : 20≤i) :
    invert x j (tick j+i) i=(!run x (tick j+i) i) := by
  rw [invert,if_neg (by unfold stamp;omega)]
  have a := ((right (run x (stamp j))).after (tick j+i-stamp j)).1
  rw [show (20:Int)+↑(tick j+i-stamp j:Nat)=↑i by unfold stamp;omega,←run_add,
    show stamp j+(tick j+i-stamp j)=tick j+i by unfold stamp;omega] at a
  exact Bool.eq_not_of_ne a

theorem inverted (g : Carries (run x) j b) :
    diagonal (invert x j) (stamp j)=[b,!b,!b,b] ∧
    (FirstFlag (invert x j) (stamp j) ↔ b=false) ∧
    (firstBeat (invert x j) (received j) ↔ b=false) := by
  have u (i : Nat) (a : 20≤i) (l : i<26) :
      invert x j (tick j+i) i=(!((Mast.fixed true (i%14)).testBit i ^^ b)) :=
    (switched x a).trans (congrArg (!·) (g.raw i (by omega) l))
  have word : diagonal (invert x j) (stamp j)=[b,!b,!b,b] := by
    change [invert x j (tick j+20) ↑(20:Nat),invert x j (tick j+21) ↑(21:Nat),
      invert x j (tick j+22) ↑(22:Nat),invert x j (tick j+23) ↑(23:Nat)]=_
    rw [u _ (by decide) (by decide),u _ (by decide) (by decide),
      u _ (by decide) (by decide),u _ (by decide) (by decide)]
    cases b <;> decide
  have v (t : Nat) (l : t<stamp j) :
      diagonal (invert x j) t=diagonal (run x) t := by
    unfold stamp at l
    unfold diagonal
    exact congr (congrArg List.cons (stable (j:=j) (i:=20) _ l))
      (congr (congrArg List.cons (stable (j:=j) (i:=21) _ (by omega)))
      (congr (congrArg List.cons (stable (j:=j) (i:=22) _ (by omega)))
      (congr (congrArg List.cons (stable (j:=j) (i:=23) _ (by omega))) rfl)))
  have p (t : Nat) (l : t<received j) : ¬beatLost (invert x j) t := by
    change ¬(_ ∧ invert x j t ↑(24:Nat)≠invert x j (t-14) ↑(24:Nat))
    rw [stable _ l,stable _ (by unfold received stamp at l;omega)]
    exact g.quiet l
  refine ⟨word,?_,?_⟩
  · rw [FirstFlag,word,and_iff_left (fun t l => by rw [v t l];exact g.prior l)]
    cases b <;> decide
  rw [firstBeat,and_iff_left p,beatLost,and_iff_right (by unfold received stamp tick;omega)]
  change invert x j (tick j+24) ↑(24:Nat)≠invert x j (received j-14) ↑(24:Nat) ↔ _
  rw [u 24 (by decide) (by decide),stable _ (by unfold received stamp;omega),show run x (received j-14) ↑(24:Nat)=false from g.fed.1]
  cases b <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
