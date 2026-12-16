import Rule30.FlareBeamPlate

/-! A diagnostic change of only the incoming cell at contact toggles the eventual report, with no changes anywhere to the west. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

theorem lower (w : Cover x u a) (f : Fits t a) (l : 143<a) :
    ∃m,Armed (run x u) (site m) := by
  let d := (8*t)%11
  have p : site d+3<a := by unfold d site;omega
  have q (i : Int) (g : i<a) : run x u i=bit (47+(i-site d)) := by
    rw [w _ g]
    exact same (by unfold d site Fits at *;omega)
  refine ⟨d,fun i g => q i (by omega),?_⟩
  rw [wrd,wrd,wrd,wrd,wrd,q _ (by omega),q _ (by omega),q _ (by omega),q _ (by omega),
      show site d-site d=0 by omega,show site d+1-site d=1 by omega,
      show site d+1+1-site d=2 by omega,show site d+1+1+1-site d=3 by omega]
  decide

theorem listen (f : Fits t a) (l : 143<a) (h : Quiet.Beam x t a b r)
    (w : Cover x t a) (z : 5≤r) :
    Column.detects (run x t) ↔ b=true := by
  obtain ⟨m,q⟩ := lower w f l
  have g := f.position
  exact detects (n:=((a-8)/13).toNat) (t:=0)
    (by rw [g];exact h) z (by rw [g];exact w) q (by intro j u;omega)

theorem veto (f : Fits t a) (l : 143<a) (h : Quiet.Beam x t a b r)
    (w : Cover x t a) (z : 5≤r) :
    Column.detects (Quiet.Beam.veto x t a) ↔ ¬Column.detects (run x t) := by
  have c : Cover (Quiet.Beam.veto x t a) 0 a := by
    intro j u
    rw [run,Quiet.Beam.veto,if_neg (by omega),w _ u]
  obtain ⟨k,q⟩ := lower c f l
  have g := f.position
  have p := detects (n:=((a-8)/13).toNat) (t:=0) (b:=!b)
    (by rw [g];exact h.edited) z (by rw [g];exact c) q (by intro j u;omega)
  rw [run] at p
  rw [p,listen f l h w z]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
