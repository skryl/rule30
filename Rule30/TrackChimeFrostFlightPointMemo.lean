import Rule30.TrackChimeFrostFlightPointSurvey

/-! Once the spacing is learned, keep it and multiply by a
table constant when the sender appends. There is never a second
survey. Supplying the tape length removes the first one too. -/
namespace Rule30.TrackChime.Frost.Flight.Point
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Memo := Option Nat
def attempt : Memo → Nat
  | none => 0
  | some _ => 1

def stores (U : Nat) (q : Memo) := q=none ∨ q=some U

inductive Move (x : Row) (i n : Nat) (b : Bool) : Memo → Word → Nat → Memo → Prop
  | bare : Move x i n b none [] (direct i n b) none
  | known {a : Word} {U : Nat} :
      Move x i n b (some U) a (direct i n b+Snap.pack a*U) (some (U*8^a.length))
  | learn {a : Word} {j t : Nat} :
      a≠[] → Survey x (i+1) (direct i n b) j t →
      Move x i n b none a (direct i n b+Snap.pack a*unitAt j)
        (some (unitAt j*8^a.length))

variable {w u a : Word} {i n y : Nat} {b : Bool} {q r : Memo}

theorem score (l : a≠[]) : 3≤Snap.pack a := by
  obtain ⟨d,v,rfl⟩ := List.exists_cons_of_ne_nil l
  rw [Snap.pack]
  cases d <;> simp [Snap.letter] <;> omega

theorem timely {j t : Nat} (g : Online.At w i (b::u) n) (l : a≠[])
    (s : Survey (seed w) (i+1) (direct i n b) j t) :
    instant j t 0<direct i n b+Snap.pack a*unitAt j := by
  have := (finish g s).2
  have := Nat.mul_le_mul_right (unitAt j) (score l)
  omega

theorem total (g : Online.At w i (b::u) n) (q : Memo) (a : Word) :
    ∃y r,Move (seed w) i n b q a y r := by
  cases q with
  | some z => exact ⟨_,_,.known⟩
  | none =>
    by_cases e : a=[]
    · subst a;exact ⟨_,_,.bare⟩
    obtain ⟨_,_,s⟩ := available (bare g)
    exact ⟨_,_,.learn e s⟩

theorem exactMove (g : Online.At w i (b::u) n) (l : stores (Online.period i (b::u)) q)
    (m : Move (seed w) i n b q a y r) :
    y=direct i n b+Snap.pack a*Online.period i (b::u) ∧
      stores (Online.period i (b::u)*8^a.length) r := by
  cases m with
  | bare => simp [stores,Snap.pack]
  | @known a U =>
    have e : U=Online.period i (b::u) := by simpa [stores] using l
    rw [e];exact ⟨rfl,.inr rfl⟩
  | learn _ s =>
    rw [(finish g s).1]
    exact ⟨rfl,.inr rfl⟩

theorem held {x : Row} (m : Move x i n b q a y r) (h : q≠none) :
    r≠none ∧ n≤y := by
  cases m with
  | bare => contradiction
  | learn => contradiction
  | known =>
    rw [direct]
    exact ⟨by simp,by omega⟩

end Rule30.TrackChime.Frost.Flight.Point
