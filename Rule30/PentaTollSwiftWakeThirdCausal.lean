import Rule30.PentaTollSwiftWakeThirdShift

/-!
Ordinary space and time for the comparison. Up to the chosen
tick the two rows coincide. There is exactly one different bit
on that tick and both evolve by Rule 30 alone afterwards.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
open Carrier
set_option Elab.async false
set_option maxHeartbeats 2100000

def place (n t : Nat) (j : Int) := ↑(offset n)+j-↑t

def test (n : Nat) (x : Row) (b c : Bool) (s : Nat) :=
  present n x b c (trial (beginAt x b c) s)

theorem physical (n : Nat) (x : Row) (b c : Bool) (y : Nat → Row) (s : Nat) (i : Int) :
    present n x b c y (delay b c+s) i=y s (i+↑(delay b c+s:Nat)-↑(offset n)) := by
  rw [present,if_pos (by omega),Nat.add_sub_cancel_left]

theorem measured (n : Nat) (x : Row) (b c : Bool) (s : Nat) (j : Int) :
    run (board x n) (delay b c+s) (place n (delay b c+s) j)=ray (beginAt x b c) s j := by
  rw [←clean _ _ b c,physical,show place n (delay b c+s) j+↑(delay b c+s:Nat)-↑(offset n)=j by
    unfold place;omega]

theorem after (n : Nat) (x : Row) (b c : Bool) (s d : Nat) (i : Int) :
    let t := delay b c+s
    test n x b c s (t+d) i=
      run (invert (ray (beginAt x b c) s) 842461) d (i+↑t-↑(offset n)) := by
  dsimp only [test]
  rw [Nat.add_assoc,physical,trial,if_pos (by omega),Nat.add_sub_cancel_left,ray,
    show i+↑(delay b c+(s+d):Nat)-↑(offset n)-↑d=i+↑(delay b c+s:Nat)-↑(offset n) by omega]

theorem alone (n : Nat) (x : Row) (b c : Bool) (s : Nat) :
    let t := delay b c+s
    Adder.Count.Alone (run (board x n)) (test n x b c s) t (place n t 842461) := by
  refine ⟨?_,?_,?_⟩
  · intro u p
    funext i
    rw [←clean _ _ b c,test,present,present]
    by_cases h : delay b c≤u
    · rw [if_pos h,if_pos h,trial,if_neg (by omega)]
    rw [if_neg h,if_neg h]
  · funext i
    rw [←clean _ _ b c,test,physical,atEdit,invert,invert,physical]
    simp only [show (i+↑(delay b c+s:Nat)-↑(offset n)=842461) ↔
      i=place n (delay b c+s) 842461 by unfold place;omega]
  intro d
  have start : test n x b c s (delay b c+s)=
      move (invert (ray (beginAt x b c) s) 842461) (↑(offset n)-↑(delay b c+s:Nat)) := by
    funext i
    rw [test,physical,atEdit,move,show i-(↑(offset n)-↑(delay b c+s:Nat))=
      i+↑(delay b c+s:Nat)-↑(offset n) by omega]
  funext i
  rw [after,start,Bell.shift,show i-(↑(offset n)-↑(delay b c+s:Nat))=
    i+↑(delay b c+s:Nat)-↑(offset n) by omega]

theorem generated {x : Row} {b c : Bool} (a : Initial x b c) (n k : Nat) (p : k<21061+n) :
    let z := beginAt x b c
    let s := send z k
    let t := delay b c+s
    let j := place n t 842461
    let e := mode z
    let old := hit n (value b c e)
    let now := hit n (value b c (!e))
    let y := test n x b c s
    run (board x n) t j=true ∧ y t j=false ∧
    Adder.Count.Alone (run (board x n)) y t j ∧
    reg (ray z) (s+4)=4 ∧ reg (ray z) (s+4+5)=3 ∧
    First (run (board x n)) old ∧ First y now ∧ ¬signal (y old) ∧
    ((e=false ∧ now=old+20) ∨ (e=true ∧ old=now+20)) := by
  let z := beginAt x b c
  have u : send z k+28≤deadline n := by
    unfold send beat cycle deadline
    cases mode z <;> simp [Bool.toNat] <;> omega
  obtain ⟨r,h,v,_⟩ := a.transmitted.before k
  have src := (measured n x b c (send z k) 842461).trans v
  have eq := alone n x b c (send z k)
  refine ⟨src,?_,eq,r,h,shift a (selected z k) u⟩
  rw [eq.2.1,invert,if_pos rfl,src]
  rfl

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
