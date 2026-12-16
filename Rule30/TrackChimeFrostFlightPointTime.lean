import Rule30.TrackChimeFrostFlightPointState

/-! All observations are chronological, including every query
of the one optional survey. After learning, every adjacent read
lies in the light cone of both raw cells of its predecessor. -/
namespace Rule30.TrackChime.Frost.Flight.Point
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {x : Row} {i n j t y : Nat} {u w a : Word} {q r : Memo} {b : Bool}

theorem order (h : Survey x i n j t) :
    i≤j ∧ instant i n 0≤instant j t 0 := by
  induction h with
  | terminal => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @next i n j t b _ _ ih =>
    have := before i n b
    omega

theorem schedule (m : Move x i n b q a y r) :
    instant i n (attempt q)<instant (i+1) y (attempt r) := by
  cases m with
  | bare => exact before i n b
  | @learn a j t l s =>
    have z := ready i n b
    rw [attempt,attempt]
    unfold instant at *
    omega
  | @known a U =>
    have z : n≤direct i n b+Snap.pack a*U := by unfold direct;omega
    exact (Stencil.path _ _ _ z 0 0 (by decide) (by decide)).1

theorem localPath (m : Move x i n b q a y r) (h : q≠none)
    (e d : Nat) (l : e≤1) (v : d≤1) :
    let u := instant i n (attempt q)
    let t := instant (i+1) y (attempt r)
    Stencil.cone u (Stencil.receiver i u+↑e) t (Stencil.receiver (i+1) t+↑d) := by
  obtain ⟨p,z⟩ := held m h
  have a (q : Memo) (h : q≠none) : attempt q=1 := by cases q <;> simp_all [attempt]
  rw [a q h,a r p]
  exact Stencil.path _ _ _ z e d l v

theorem during (g : Online.At w i (b::u) n) (l : a≠[])
    (s : Survey (seed w) (i+1) (direct i n b) j t) :
    instant i n 0<instant (i+1) (direct i n b) 0 ∧
    instant (i+1) (direct i n b) 0≤instant j t 0 ∧
    instant j t 0<instant (i+1) (direct i n b+Snap.pack a*unitAt j) 1 := by
  have z := timely g l s
  refine ⟨before i n b,(order s).2,?_⟩
  unfold instant at *
  omega

theorem samePair {w : Word} (i n k : Nat) :
    pairAt (seed w) i n k=pairAt (seed w) i n 0 := by
  have west (k : Nat) :
      run (seed w) (instant i n k) (Stencil.receiver i (instant i n k))=
        Stencil.trace i (age w+(n+Stencil.lead i)) := by
    change Ruler.frame (seed w) (instant i n k) (Stencil.offset i)=_
    rw [instant,seed,←Ruler.add,←Nat.add_assoc]
    exact Stencil.recurrent (Stencil.complement i) _ k
  change (_,Stencil.east (seed w) i (instant i n k))=(_,Stencil.east (seed w) i (instant i n 0))
  rw [west,west,Stencil.eastAt,Stencil.eastAt]

end Rule30.TrackChime.Frost.Flight.Point
