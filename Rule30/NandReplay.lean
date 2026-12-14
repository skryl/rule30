import Rule30.NandArchive

/-!
The original left command is rewritten twice after the NOR
reads. A separate control bit appears three rays to its right.
Changing either the left bit or the control at this point
changes the new value. No other cell needs to be touched.
-/
namespace Rule30.NandPair
open Packet Stride Forward.Cert
open Pulse (cell)

namespace Replay
open NandPair.Cert

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def p174 (x z : Bool) := parse (match x,z with
  | false,false => "333311313131331331333331331133133131331331111313333311311131313"
  | false,true  => "333311313131333313311333333313313133331333313333333131113"
  | true,false  => "1131313133133133333333311331333133331111133331113313313333113"
  | true,true   => "1131313133133133333111331313313333113333331331331333113113331")

theorem time (x z : Bool) : elapsed (p174 x z) = 137 := by
  decide +revert +kernel

/-- Bits from the original left address to its right.
Bit zero is the complement of the first write. Bit three
is a fresh command that does not depend on the NAND selector. -/
def context (x y z : Bool) :=
  (match x,z with
    | false,false => 1646
    | false,true => 326
    | true,false => 984
    | true,true => 1472) + (y ^^ x).toNat

def t174 (d c : Data) (x : Bool) := evolve (t37 d c x x x) 137

theorem before (d c : Data) (x : Bool) :
    checkSteps (t174 d c x) 692 (k37 x) (t37 d c x x x) (p174 x c.2) = true ∧
    agree 11 ((t174 d c x) >>> 681) (context x c.1 c.2) = true := by
  rcases d with ⟨a,b⟩
  rcases c with ⟨y,z⟩
  decide +revert +kernel

theorem raw (x y z : Bool) :
    (context x y z).testBit 0 = (y ^^ x) ∧
    (context x y z).testBit 3 = !z := by decide +revert +kernel

/-- Substitute any stored value and any control independently. -/
theorem change (x y z u c : Bool) :
    (evolve (edit (edit (context x y z) 0 u) 3 c) 5).testBit 0 = ((!u) ^^ c) := by
  decide +revert +kernel

/-- At the second result, the next two cells present the
right output and a bit masked by that output. -/
theorem after (x y z : Bool) (d : Data) :
    checkSteps (evolve (t37 d (y,z) x x x) 142) 684 (k37 x) (t37 d (y,z) x x x)
      (p174 x z ++ parse "131") = true ∧
    (evolve (t37 d (y,z) x x x) 142).testBit 681 = (y ^^ x ^^ z) ∧
    (evolve (t37 d (y,z) x x x) 142).testBit 682 = (z ^^ x) ∧
    (evolve (t37 d (y,z) x x x) 142).testBit 683 = (x && !z) := by
  rcases d with ⟨a,b⟩
  decide +revert +kernel

variable {r : Row} {j : Int} {x : Bool} {w : Program}

theorem window (h : Ready r j x w) :
    Has (run r 174) (j-77) 11 (context x (w 0).1 (w 0).2) := by
  have g := before (w 1) (w 0) x
  have a := sound (strip37 h x x) g.1
  rw [time,unchanged37 h,unchanged10 h,← run_add,← run_add,
    show j-895+↑(137:Nat)=j-758 by omega] at a
  have l : Has (run r 174) (j-77) 11 ((t174 (w 1) (w 0) x) >>> 681) := by
    intro i hi
    rw [Nat.testBit_shiftRight,a _ (by omega)]
    congr 1;omega
  exact l.replace (Nat.le_refl _) g.2

theorem output (h : Ready r j x w) :
    run r 179 (j-72) = ((w 0).1 ^^ x ^^ (w 0).2) ∧
    run r 179 (j-71) = ((w 0).2 ^^ x) ∧
    run r 179 (j-70) = (x && !(w 0).2) := by
  have g := after x (w 0).1 (w 0).2 (w 1)
  have a := sound (strip37 h x x) g.1
  have t : elapsed (p174 x (w 0).2 ++ parse "131") = 142 := by
    cases x <;> cases (w 0).2 <;> decide +kernel
  rw [t,unchanged37 h,unchanged10 h,← run_add,← run_add,
    show j-895+↑(142:Nat)=j-753 by omega] at a
  have z := g.2
  change Has _ _ _ (evolve (t37 (w 1) ((w 0).1,(w 0).2) x x x) 142) at a
  rw [a _ (by decide),a _ (by decide),a _ (by decide),show j-753+↑(681:Nat)=j-72 by omega,
    show j-753+↑(682:Nat)=j-71 by omega,show j-753+↑(683:Nat)=j-70 by omega] at z
  exact z

theorem restore (h : Ready r j x w) : run r 180 (j-71) = (w 0).1 := by
  obtain ⟨a,b,c⟩ := output h
  rw [show (180:Nat)=179+1 by decide,run,step,localRule,
    show j-71-1=j-72 by omega,show j-71+1=j-70 by omega,a,b,c]
  cases x <;> cases (w 0).1 <;> cases (w 0).2 <;> decide

end Replay

end Rule30.NandPair
