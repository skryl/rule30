import Rule30.TrackTripletRange

namespace Rule30.TrackTriplet
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open TrackClock
open Latch (table)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

open TrackChime (next value)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem other (x : Nat) (a : i<8) (b : i≠5) (d : Nat) :
    value x i d=value 0 i d := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=6 ∨ i=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem middle (p : Fin 8) (a : Fin 11) :
    p.val≠5 → value 0 p.val (a.val+6)=13 →
      (p.val=2 ∧ a.val+6=10) ∨ (p.val=0 ∨ p.val=4) ∧ a.val+6=7 := by
  decide +revert +kernel

private theorem initial (p : Fin 8) (a : Fin 11) :
    p.val≠5 → value 0 p.val (a.val+6)=22 →
      ((p.val+(a.val+6))%8=2 ∧ a.val+6=10) ∨
        (p.val+(a.val+6))%8=6 := by
  decide +revert +kernel

private theorem reverse (x : Fin 35) (b : Fin 11) :
    value x.val 5 8=22 ∨ value x.val 5 16=22 →
    value x.val 5 (b.val+6)≠13 := by
  decide +revert +kernel

/-- Three consecutive high arrivals suffice. The intervening lows
are absent at the receiver. The proof eliminates the two possible
aliases using the structure of appendant boundaries. -/
theorem pair {x : Nat} (l : x<35) (a : next (stream P w) i j)
    (b : next (stream P w) j k) (p : value x (i%8) (j-i)=22)
    (q : value x (j%8) (k-j)=13) : j=i+10 ∧ k=i+20 := by
  have r := range a
  have s := range b
  obtain ⟨u,h⟩ : ∃ u : Fin 11,j-i=u.val+6 := ⟨⟨j-i-6,by omega⟩,by dsimp;omega⟩
  obtain ⟨v,g⟩ : ∃ v : Fin 11,k-j=v.val+6 := ⟨⟨k-j-6,by omega⟩,by dsimp;omega⟩
  have f : j%8≠5 := by
    intro z
    by_cases d : i%8=5
    · rw [z,g] at q
      rw [d] at p
      apply reverse ⟨x,l⟩ v _ q
      rcases show j-i=8 ∨ j-i=16 by omega with e|e
      · rw [e] at p;exact .inl p
      rw [e] at p;exact .inr p
    rw [other _ (by omega) d,h] at p
    have z' := initial ⟨i%8,by omega⟩ u d p
    dsimp only at z'
    omega
  rw [other _ (by omega) f,g] at q
  have z := middle ⟨j%8,by omega⟩ v f q
  dsimp only at z
  have e : j%8=2 ∧ k-j=10 := by omega
  have d : i%8≠5 := by
    intro m
    exact noPair a b (by omega) (by omega) e.2
  rw [other _ (by omega) d,h] at p
  have z' := initial ⟨i%8,by omega⟩ u d p
  dsimp only at z'
  omega

end Rule30.TrackTriplet
