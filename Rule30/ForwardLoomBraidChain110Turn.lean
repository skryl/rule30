import Rule30.ForwardLoomBraidChain110Gate

/-! The middle input is at tick 9, site 1. The last input is at
tick 8, site 1 relative to the intermediate station. Replacing
either cell leaves the rest of the western control tape valid. -/
namespace Rule30.ForwardLoom.Braid.Chain110
open Routing.Op (LeftEq readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit)
open Scan (rule110)

def viaB (x : Row) (v : Bool) := view (run (edit (run x 9) 1 v) 4) (-10)
def viaC (x : Row) (w : Bool) := view (run (edit (run x 8) 1 w) 5) (-7)

variable {x y : Row} {a b c : Bool}

theorem middleWest (l : LeftEq x ((middle b).load y)) (v : Bool) :
    LeftEq (viaB x v) y := by
  have h := (readied (safeMiddle b) l).2
  intro i u
  rw [←h _ u,viaB,view]
  change _=run x 13 (i+13-23)
  rw [show i+13-23= -10+i by omega,show 13=9+4 by decide,run_add]
  apply light_cone
  intro j _ t
  rw [edit,if_neg (by omega)]

theorem lastWest (l : LeftEq x ((last c).load y)) (w : Bool) :
    LeftEq (viaC x w) y := by
  have h := (readied (safeLast c) l).2
  intro i u
  rw [←h _ u,viaC,view]
  change _=run x 13 (i+13-20)
  rw [show i+13-20= -7+i by omega,show 13=8+5 by decide,run_add]
  apply light_cone
  intro j _ t
  rw [edit,if_neg (by omega)]

theorem admit (l : LeftEq x ((middle b).load y)) (h : Holds x a) (v : Bool) :
    run x 9 1=b ∧ LeftEq (viaB x v) y ∧ Active (viaB x v) a v := by
  let tail (i : Nat) := x (0+↑(12:Nat)+i)
  have more := Packet.Has.append h (show Has x (0+↑(12:Nat)) 6 (pack tail 6) by
    intro i g
    simp only [tail,pack_bit,g,decide_true,Bool.true_and])
  have cmd : Has x (-23) 23 (middle b).bits := (readied (safeMiddle b) l).1
  have r := (cmd.append more).after 9 (m:=23) (by decide)
  obtain ⟨i,k⟩ := middleTable a b ⟨pack tail 6,pack_lt _ _⟩
  have u := ((inject (i:=15) r v).after 4 (m:=15) (by decide)).replace (by decide) (k v)
  refine ⟨(r 15 (by decide)).symm.trans i,middleWest l v,?_⟩
  intro j g
  rw [u j g,viaB,view]
  rw [Int.zero_add]
  rfl

theorem finish (l : LeftEq x ((last c).load y)) (h : Active x a b) (w : Bool) :
    run x 8 1=c ∧ LeftEq (viaC x w) y ∧ Holds (viaC x w) (rule110 a b w) := by
  let tail (i : Nat) := x (0+↑(15:Nat)+i)
  have more := Packet.Has.append h (show Has x (0+↑(15:Nat)) 3 (pack tail 3) by
    intro i g
    simp only [tail,pack_bit,g,decide_true,Bool.true_and])
  have cmd : Has x (-20) 20 (last c).bits := (readied (safeLast c) l).1
  have r := (cmd.append more).after 8 (m:=22) (by decide)
  obtain ⟨i,k⟩ := lastTable a b c ⟨pack tail 3,pack_lt _ _⟩
  have u := ((inject (i:=13) r w).after 5 (m:=12) (by decide)).replace (by decide) (k w)
  refine ⟨(r 13 (by decide)).symm.trans i,lastWest l w,?_⟩
  intro j g
  rw [u j g,viaC,view]
  rw [Int.zero_add]
  rfl

end Rule30.ForwardLoom.Braid.Chain110
