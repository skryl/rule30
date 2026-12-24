import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcControl

/-! The same maximum-speed mask works on both physical inputs.
A change at departure has a different diagnostic consequence at
the odd geometry. It changes the guard, while the next target
bit still uses the undisturbed eastern copy of the control. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Carrier (ray)
open Rail (Pair Contact travel)
open Trio (bit)

def oddResponse (x : Row) (j u d : Nat) :=
  ∀y : Row,Rail.east y (ray x u) 118 →
    ray y (d+1) (↑j-1)=(y 118 ^^ bit x 118 u) ∧ ray y (d+1) j=bit x j (u+d+1)

private theorem odd {x : Row} {j u d : Nat} (g : j=118+2*d+3)
    (z : ray x (u+d+1) (↑j-1)=false) : oddResponse x j u d := by
  intro y h
  have f : (↑j:Int)-1=travel 118 (d+1) := by unfold travel;omega
  have a : ray (ray x u) (d+1) (↑j-1)=false := by
    rw [←Carrier.add,←Nat.add_assoc]
    exact z
  rw [f,Rail.path] at a
  have m := (show ∀b c : Bool,(b ^^ c)=false → c=b by decide) _ _ a
  constructor
  · rw [f,Rail.path,Rail.unchanged h,m]
    rfl
  rw [Rail.shadow h _ _ (by omega),←Carrier.add,←Nat.add_assoc]
  rfl

structure Delivery (q : Bool) (j u d : Nat) : Prop where
  sent : bit (input q) 118 u=(q ^^ sender u)
  mask : Rail.mask (ray (input q) u) 118 d=sign j u d
  arrived : ray (input q) (u+d) (travel 118 d)=source (input q) (u+d) j
  pulse : source (input q) (u+d) j=(q ^^ control j u d)
  zero : ray (input q) (u+d) (↑j-1)=false
  write : bit (input q) j (u+d+1)=(bit (input q) j (u+d) ^^ (q ^^ control j u d))
  even : j=118+2*d+2 → Contact (input q) 118 j u d (q ^^ sender u)
    (bit (input q) j (u+d)) (sign j u d)
  oddGuard : j=118+2*d+3 → oddResponse (input q) j u d

theorem delivery {n u : Nat} (l : 1<n) (z : thresholdAt n≤u)
    (a : signal (input false) 118 (position n) 4 (length n) u) (q : Bool) :
    Delivery q (position n) u (length n) := by
  have p := mid q l
  have g := geometry l
  have r := p.right (u+length n) (by omega)
  have y := endpoint p z g
  have c := wire a q
  have b := y.trans c
  rw [Carrier.add,Rail.path,bit] at b
  obtain ⟨e,f⟩ := live a q
  refine ⟨e,Bool.xor_right_inj.mp b,y,f,r.zero,?_,?_,?_⟩
  · rw [bit,bit,r.write,f]
  · intro v
    rw [e] at c
    exact Rail.realize p z v ⟨e,rfl,c⟩
  intro v
  exact odd v (p.right _ (by omega)).zero

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
