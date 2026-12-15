import Rule30.DoubleTapePentBeatLate

/-! A direct packed certificate of the universal inter-pass seam.
The last samples are independent of both adjacent literals. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
open Ruler Routing.Op Two.Feedback
set_option Elab.async false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

private def control := 0x6c62978613dafeadfde6d724326d89ce3329da913d3400ca836bdf8900996a6fd7cb7e9b247e8cb86e91b2c0a38187c3ffae6bd22d0772ac7fd9d6554bd76d14bb92df3886d1fd25af7fddcb2e80043b5dadade12fa23507527a178a1727d72ffe2
private def init := 0x37852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cca479ebf625b8e74f44ffd418402208ca6c502994eee965d95a85509ef7f366eea2f8e2e466f19bdb6df0372c94bfec6611fa139f00cfa8a33712c59d32205d6e4e430
def seam := 0x7a3365bab7824a08559f7ccf097bf1318cc11b408b58b9c3523c27d874581af5a37807320a844340a5d6e1750bbffb2750081483875e8931e4be79fd30b2f793aa8b2

private def proxy := Seal.image 533 init

set_option maxHeartbeats 10000000 in
private theorem checked :
    Seal.check exitCodes control=true ∧
    (∀ i : Fin 1066,init.testBit (533+i.val)=stock 0 (i.val-7)) ∧
    ((evolve init 533) &&& Rule30.Plan.Packed.ones 533)=control >>> 246 ∧
    trail init 533 533=seam := by decide +kernel

private theorem right : Edge proxy := by
  intro i hi
  have c (j : Int) (lo : 0≤j) (h : j≤1) : frame proxy i j=stock i (j-7) := by
    have w : frame proxy i j=frame (shift (stock 0) (-7)) i j := by
      apply light_cone
      intro k r s
      rw [proxy,Seal.image,shift,show (k+↑(533:Nat)).toNat=533+k.toNat by omega]
      exact (checked.2.1 ⟨k.toNat,by omega⟩).trans
        (congrArg (stock 0) (by dsimp only;omega))
    rw [w,move,phase,Nat.zero_add,shift];rfl
  rw [c 0 (by decide) (by decide),c 1 (by decide) (by decide)]
  exact ⟨rfl,rfl⟩

variable {x y : Row} {d i : Nat} {q : State} {v : Loop}

private theorem match_end (v : Loop) (z : Row) : Pins (v.make z) 533 (frame proxy 533) := by
  have lo : Down (shift (v.make z) 2) (Control.Dense.load exitCodes (Control.Dense.load v.device.tape (supply v.drift z))) := by
    intro j _
    rw [shift,shift,show j+ -2+2=j by omega];rfl
  have c := Seal.fixed lo exit_safe checked.1 (n:=779) rfl
  intro j a b
  let n := (j+533).toNat
  have f : n<533 := by dsimp [n];omega
  have h := c (246+n) (by omega)
  rw [shift,show -2-↑(779:Nat)+↑(246+n:Nat)+2=j by dsimp [n];omega] at h
  have e := (Seal.image.filled 533 init).after 533 n
  rw [show -↑(533:Nat)+↑n=j by dsimp [n];omega] at e
  rw [h,proxy,e,←Nat.testBit_shiftRight,←checked.2.2.1,Nat.testBit_and,
    Rule30.Plan.Packed.ones_bit,decide_eq_true f,Bool.and_true]

theorem late {z : Row} (a : Impact d x y q) (b : LeftEq y (v.make z)) (l : i<533) :
    run (wake d x) i 0=seam.testBit i := by
  have h : Pins (frame (wake d x) 533) 533 (frame proxy 533) :=
    fun j lo hi => (wake_end a j hi).trans ((b j hi).trans (match_end v z j lo hi))
  rw [(wake_edge a).unique right h l,←checked.2.2.2,trail_bit _ _ l]
  have e := (Seal.image.filled 533 init).after i (533-i)
  rw [frame,show -↑(533:Nat)+↑(533-i:Nat)+↑i=(0:Int) by omega] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
