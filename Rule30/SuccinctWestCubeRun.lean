import Rule30.SuccinctWestCubeRollRun
import Rule30.SuccinctWestCubeLatch

/-! A generated product controls a bit flip on the same orbit, twelve
ticks after the decision. The target is a fourth independent operand.
For the entire run up to the flip, all sites west of the 26-site packet
can be chosen arbitrarily. -/
namespace Rule30.Succinct.West.Wave.Cube.Four
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 5100000
attribute [local irreducible] Rule30.run

def lane (u v e q : Bool) := 8*u.toNat+4*v.toNat+2*e.toNat+q.toNat

theorem lanes : ∀u v e q,lane u v e q<256 ∧ ∀i : Fin 23,
    bit 256 Roll.bundle i.val (lane u v e q)=(edge u v e q).testBit i.val := by
  decide +kernel

variable {x y : Row} {k : Nat} {u v e q : Bool}

theorem aboard (h : Ready x k u v e q) :
    Roll.At x (left k-7) 0 Roll.bundle (lane u v e q) := by
  constructor
  · intro i l
    rw [(lanes u v e q).2 ⟨i,l⟩,edge,Nat.testBit_shiftRight,
      show left k-7+↑i=left k-10+↑(3+i:Nat) by omega,h.1 _ (by omega)]
  intro i
  rw [show left k-7+23+↑i=left k-10+↑(26:Nat)+↑i by omega,h.2]
  unfold Transport.supply pattern
  rw [show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]

theorem last (h : Ready x (8*k) u v e q) :
    Gate (run x (137216*k)) u v e q := by
  have b := Roll.cruise (aboard h) (lanes u v e q).1 k
  rw [show left (8*k)-7+↑(137216*k:Nat)= -72 by unfold left date;omega] at b
  constructor
  · intro i l
    exact (b.1 _ l).symm.trans ((lanes u v e q).2 ⟨i,l⟩)
  intro i
  rw [show -72+↑(23:Nat)+↑i=(-72:Int)+23+↑i by omega,b.2]
  unfold Transport.supply pattern
  rw [show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]

theorem timing (k : Nat) : date (8*k)=137216*k+65 := by unfold date;omega

theorem flip (h : Ready x (8*k) u v e q) :
    run x (date (8*k)+12) 5=(q ^^ (u && v && e)) := by
  rw [timing,Nat.add_assoc,run_add]
  exact update (last h)

theorem control (h : Ready x (8*k) u v e q)
    (a : ∀i : Int,-7≤i → i≤17 → i≠0 → y i=run x (date (8*k)) i) :
    run y 12 5=(q ^^ y 0) := by
  rw [timing,run_add] at a
  exact downstream (last h) a

theorem previous (h : Ready x (8*k) u v e q)
    (a : ∀i : Int,-8≤i → i≤18 → i≠ -1 → y i=run x (date (8*k)-1) i) :
    run y 13 5=(q ^^ !(y (-1))) := by
  rw [show date (8*k)-1=137216*k+64 by rw [timing];omega,run_add] at a
  exact upstream (last h) a

theorem execute (h : Ready x (8*k) u v e q) :
    let t := date (8*k)
    run x (t-2) (-2)=(v && e) ∧ run x (t-1) (-1)=(!(u && v && e)) ∧
    run x t 0=(u && v && e) ∧ run x t 5=u ∧ run x t 9=(v && e) ∧
    run x (t+12) 5=(q ^^ run x t 0) := by
  have a := wires (triple h)
  have b := registers (triple h)
  exact ⟨a.1,a.2.1,a.2.2.1,b.1,b.2,(flip h).trans
    (congrArg (fun z => q ^^ z) a.2.2.1.symm)⟩

end Rule30.Succinct.West.Wave.Cube.Four
