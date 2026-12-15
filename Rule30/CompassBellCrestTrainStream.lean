import Rule30.CompassBellCrestTrainShadow

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
open Pulse (Word)

variable {w v : Word} {i : Nat}

theorem commonVisit (e : w.length=v.length) (k : Nat) (l : i<w.length+k+1) :
    visit (stream w k) i=visit (stream v k) i := by
  have a : i<(stream w k).h := l
  have b : i<(stream v k).h := by change i<v.length+k+1;omega
  have d : (stream w k).h=(stream v k).h := by simp [stream,e]
  have g := Swap.calendar w k i
  have q := Swap.calendar v k i
  rw [e] at g
  rw [aligns a,aligns b,slots,slots,rank,rank,d];omega

theorem displayed (l : i<w.length) (k : Nat) :
    let a := stream w k
    Ready a (visit a (i+1)) ∧ (atStep a (visit a (i+1))).phase≠target.mark ∧
    (atStep a (visit a (i+1))).tape.head?=some w[i] ∧ tap a (i+1)=w[i] := by
  dsimp only
  have p : i+1<(stream w k).h := by change i+1<w.length+k+1;omega
  obtain ⟨b,c⟩ := passes p
  rw [sampled p,value p,written l]
  exact ⟨b,c,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
