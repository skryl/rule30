import Rule30.TrackEchoEdges

namespace Rule30.TrackEcho
open DoubleRelay.Bobbin.Track hiding kind Kind
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.B75
open ForwardLoom.B75.Diagonal (scan stutter mode)
open TrackChime.Trio (State)
open TrackChime.Beat (Kind kind)
open TrackChime (next value adjust)
open TrackTriplet (stream arrival)
set_option Elab.async false

variable {P w : Word} {i j k d a b c n m : Nat} {H : Prop}
variable {u v : Nat → Bool} {p q : Nat → Nat}

open TrackTriplet (extra range)
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def tone (P w : Word) (i : Nat) := arrival P w (adjust w) i%35

private theorem other (x : Nat) (a : i<8) (b : i≠5) (d : Nat) :
    value x i d=value 0 i d := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=6 ∨ i=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem plain (p : Fin 8) (d : Fin 11) :
    p.val≠5 → value 0 p.val (d.val+6)≠0 ∧
      (value 0 p.val (d.val+6)=22 → (p.val+(d.val+6))%8≠5) := by
  decide +revert +kernel

private theorem twice (x : Fin 35) (d : Fin 11) :
    value x.val 5 8=22 ∨ value x.val 5 16=22 →
    value x.val 5 (d.val+6)=0 → d.val+6=10 := by
  decide +revert +kernel

private theorem finalStep (d : Fin 11) :
    value 0 7 (d.val+6)≠0 ∧ value 0 7 (d.val+6)≠13 := by
  decide +revert +kernel

theorem width (a : next (stream P w) i j) :
    ∃d : Fin 11,j-i=d.val+6 := by
  have := TrackTriplet.range a
  exact ⟨⟨j-i-6,by omega⟩,by dsimp;omega⟩

/-- Two distinct phase-23 highs immediately after phase 26 are
possible only at an exceptional pair of phase-five commands.
They force the next high away from both matching phases. -/
theorem impossible (a : next (stream P w) i j) (b : next (stream P w) j k)
    (c : next (stream P w) k m)
    (e : value (extra P) (i%8) (j-i)=22) (f : value (extra P) (j%8) (k-j)=0)
    (g : value (extra P) (k%8) (m-k)=0 ∨ value (extra P) (k%8) (m-k)=13) :
    False := by
  obtain ⟨x,h⟩ := width a
  obtain ⟨y,l⟩ := width b
  obtain ⟨z,t⟩ := width c
  have j5 : j%8=5 := by
    apply Classical.byContradiction
    intro r
    rw [other _ (by omega) r,l] at f
    exact (plain ⟨j%8,by omega⟩ y r).1 f
  have i5 : i%8=5 := by
    apply Classical.byContradiction
    intro r
    rw [other _ (by omega) r,h] at e
    have v := (plain ⟨i%8,by omega⟩ x r).2 e
    dsimp only at v
    omega
  rw [i5] at e
  rw [j5,l] at f
  have v : value (extra P) 5 8=22 ∨ value (extra P) 5 16=22 := by
    rcases show j-i=8 ∨ j-i=16 by omega with r|r
    · rw [r] at e;exact .inl e
    rw [r] at e;exact .inr e
  have d := twice ⟨extra P,Nat.mod_lt _ (by decide)⟩ y v f
  rw [show k%8=7 by omega,other _ (by decide) (by decide),t] at g
  exact g.elim (finalStep z).1 (finalStep z).2

end Rule30.TrackEcho
