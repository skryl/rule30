import Rule30.MovingReelDefect

/-! All four recurrent three-cell words can travel intact.
A single adjacent bit switches the identity to a test of C.
Its western continuation is completely independent of this bit. -/
namespace Rule30.MovingReel
open CyclicScan
open Routing (Op)
open Routing.Op (LeftEq Pins readied preserve)
open ForwardLoom.Braid (view view_run)

def railPort (b : Bool) : Op := ⟨10,16,if b then 32508 else 65276,9⟩
def skirt : Op := ⟨10,15,32508,9⟩

def readPort (s : Register) (b : Bool) := if b then showBit (!s.c) else s

theorem readPort.ok {s : Register} (h : s.ok=true) (b : Bool) : (readPort s b).ok=true := by
  cases b
  · exact h
  exact datum.ok _

theorem readPort.bit (v b : Bool) : readPort (showBit v) b=showBit (v ^^ b) := by decide +revert

set_option maxHeartbeats 1500000 in
theorem railPort.safe (b : Bool) : (railPort b).Safe := by
  cases b <;> exact ⟨by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 2500000 in
theorem skirt.safe : skirt.Safe := ⟨by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 1600000 in
theorem railPort.pass (s : Register) (h : s.ok=true) (b : Bool) :
    let t := readPort s b
    ∀ j : Fin 16,(railPort b).gate 3 (pins s.a s.b s.c) (pins t.a t.b t.c) j.val=true := by
  cases s;decide +revert +kernel

def swapSite (x : Row) (b : Bool) : Row := fun i => if i= -1 then !b else x i

variable {x y : Row} {s : Register} {a b : Bool}

theorem railPort.go (h : s.placed x) (o : s.ok=true) (g : LeftEq x ((railPort b).load y)) :
    LeftEq (Twin.after x 10 (-6)) y ∧ (readPort s b).placed (Twin.after x 10 (-6)) := by
  obtain ⟨q,z⟩ := readied (railPort.safe b) g
  have f := Op.act (railPort.safe b) q h (railPort.pass s o b)
  rw [Twin.turn (railPort b) x (-6) (by rfl)] at z f
  exact ⟨z,f⟩

theorem railPort.same (a b : Bool) (y : Row) :
    LeftEq (swapSite ((railPort a).load y) b) ((railPort b).load y) := by
  let x := (railPort a).load y
  let v := swapSite x b
  obtain ⟨z,w⟩ := Op.ready (railPort.safe a) y
  have f : skirt.Present (view x (-1)) := by
    intro j l
    have e := z j (by change j<15 at l;change j<16;omega)
    have k : ∀i : Fin 15,skirt.bits.testBit i.val=(railPort a).bits.testBit i.val := by
      cases a <;> decide
    rw [k ⟨j,l⟩,e,view]
    congr 1
    change (-16:Int)+↑j= -1+(-15+↑j)
    omega
  have z' : (railPort b).Present v := by
    intro j l
    change j<16 at l
    change (railPort b).bits.testBit j=v (-16+↑j)
    by_cases p : j=15
    · subst j
      rw [show (-16:Int)+↑(15:Nat)= -1 by decide]
      change (railPort b).bits.testBit 15=(!b)
      cases b <;> decide
    have k : ∀i : Fin 15,(railPort b).bits.testBit i.val=(railPort a).bits.testBit i.val := by
      cases a <;> cases b <;> decide
    rw [k ⟨j,by omega⟩]
    unfold v swapSite
    rw [if_neg (by omega)]
    exact z j l
  have e := Op.shield skirt.safe f (y:=view v (-1)) (by
    intro i l;rw [view,view,show v=swapSite x b by rfl,swapSite,if_neg (by omega)])
  obtain ⟨p,r⟩ := Op.ready (railPort.safe b) y
  intro i l
  apply Op.recover (n:=(-i).toNat) (railPort.safe b) z' p _ i (by change -(↑(16+(-i).toNat):Int)≤i;omega) l
  intro j _ u
  rw [r j u,←w j u]
  have k := e j u
  rw [Op.turn,Op.turn,view_run,view_run,view,view] at k
  change run x 10 (-1+(j+10-15))=run v 10 (-1+(j+10-15)) at k
  rw [show (-1:Int)+(j+10-15)=j+10-16 by omega] at k
  exact k.symm

end Rule30.MovingReel
