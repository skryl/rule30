import Rule30.PentaTollSwiftBootRemote

/-! Six finite western slots suffice to determine the entire answer
of the two-pickup station. Its periodic left background is fixed
once, independently of the finite input. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Remote
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def trial (w : List Bool) : Row := fun i =>
  if i < -834444 then false
  else if i<0 then build cards menu 0 6 i
  else if i<8 then row cards menu i
  else if l : (i-8).toNat<w.length then w[(i-8).toNat] else false

theorem east (w : List Bool) (j : Nat) :
    rig.row w (8+↑j)=if a : j<w.length then w[j] else false := by
  have h := Eye.appendInput_right tape Preload.zeros w j
  rw [edge] at h
  simpa [rig,Period.read,Preload.zeros] using h

theorem agreement (w : List Bool) (i : Int) (l : -834444≤i) :
    trial w i=rig.row w i := by
  rw [trial,if_neg (by omega)]
  split
  · rename_i a
    exact ((installed w).base i a |>.trans (pins cards menu 0 6 i (by omega) a)).symm
  split
  · rename_i a
    exact ((Eye.appendInput_left tape _ _ i (by rw [edge];exact a)).trans (congrFun fixed.built i)).symm
  have h := east w (i-8).toNat
  rw [show (8:Int)+↑(i-8).toNat=i by omega] at h
  exact h.symm

theorem reads (w : List Bool) :
    first (rig.row w)=run (trial w) 416878 220 ∧ second (rig.row w)=run (trial w) 834100 220 :=
  ⟨(physical _).1.trans (cone (agreement w) _ _ (by omega)).symm,
   (physical _).2.trans (cone (agreement w) _ _ (by omega)).symm⟩

theorem answer (w : List Bool) :
    let x := rig.row w
    let a := run (trial w) 416878 220
    let b := run (trial w) 834100 220
    run x 486767 (-1)=a ∧
    (∀r,r<3 → run x (length*(3+r)) 4=a ∧ run x (length*(6+r)) 4=b) ∧
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (∀t,sparse (run x) t ↔ t=845679 ∧ a=false ∧ b=true) := by
  dsimp only
  have e := installed w
  rw [←(reads w).1,←(reads w).2]
  exact ⟨sent e,held e,fun t=>(e.every t).1,alarm e⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Remote
