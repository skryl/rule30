import Rule30.DoubleTapePentRewrite

/-!
A shielded width-eighteen prefix of a dense command permits either
choice of the nineteenth bit. The preimage below that bit is shared.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Contact
open Two.Feedback Control Routing Routing.Op Rule30.Packet
set_option Elab.async false

def short (q : Nat) : Op := ⟨13,18,q,10⟩
private def back (x : Row) : Row := fun j => x (j-1)

private theorem shifted (x : Row) (q r : Nat) (j : Int) :
    (short q).turn (back x) j=(Dense.cmd r).turn x j := by
  change run (fun i => x (i-1)) 13 (j+13-18)=run x 13 (j+13-19)
  rw [Recurrent.translate,show j+13-18-1=j+13-19 by omega]

theorem restored {q r : Nat} {x y : Row} (s : (short q).Safe)
    (a : (Dense.cmd q).Safe) (b : (Dense.cmd r).Safe) (h : agree 18 q r=true)
    (e : ∀ j< -1, x j=(Dense.cmd q).load y j) (p : x (-1)=r.testBit 18) :
    LeftEq x ((Dense.cmd r).load y) := by
  let z := (Dense.cmd q).load y
  obtain ⟨f,k⟩ := Routing.Op.ready a y
  have src : Has z (-19) 19 q := f
  have u : (short q).Present (back z) := by
    intro i hi
    change i<18 at hi
    change q.testBit i=z (-18+i-1)
    rw [show (-18:Int)+i-1= -19+i by omega]
    exact src i (by omega)
  have g : LeftEq (back z) (back x) := fun j _ => (e (j-1) (by omega)).symm
  have w : (Dense.cmd r).Present x := by
    intro i hi
    change i<19 at hi
    change r.testBit i=x (-19+i)
    by_cases v : i=18
    · subst i
      rw [show (-19:Int)+↑(18:Nat)= -1 by decide,p]
    rw [e _ (by omega)]
    exact Has.replace src (m:=18) (by decide) h i (by omega)
  have v := Routing.Op.ready b y
  intro i hi
  apply Routing.Op.recover b (n:=(-i).toNat) w v.1 _ i (by omega) hi
  intro j _ hj
  have t := Routing.Op.shield s u g j hj
  rw [shifted z q q,shifted x q r] at t
  exact t.symm.trans ((k j hj).trans (v.2 j hj).symm)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Contact
