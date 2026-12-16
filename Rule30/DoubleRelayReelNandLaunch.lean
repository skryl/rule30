import Rule30.DoubleRelayReelNandPin

/-!
An optional six-tick launch makes the two neighboring inputs from
two initial physical cells at offsets three and six. No other site
depends on their values. The first complete pair of outputs is then
the OR of those original inputs and the negation of the first.
-/
namespace Rule30.DoubleRelay.Reel.Nand
open Packet Routing Routing.Op
open Plan.Packed (join)
set_option Elab.async false

def starter : Op := ⟨6,10,34,5⟩
def beginWord (a b : Bool) := 3+8*a.toNat+64*b.toNat
def beginRow (a b : Bool) (r : Row) : Row := fun i =>
  if i<0 then starter.load stock.tape i else
  if i<10 then (beginWord a b).testBit i.toNat else r i
def enter (x : Row) : Row := starter.turn x

theorem starterSafe : starter.Safe := by constructor <;> decide +kernel

theorem beginRead (a b : Bool) (r : Row) :
    (beginRow a b r 3,beginRow a b r 6)=(a,b) := by
  change ((beginWord a b).testBit 3,(beginWord a b).testBit 6)=_
  decide +revert +kernel

theorem beginSame (a b c d : Bool) (r : Row) (i : Int) (h : i≠3) (g : i≠6) :
    beginRow a b r i=beginRow c d r i := by
  unfold beginRow
  split
  · rfl
  split
  · have e (a b c d : Bool) (j : Fin 10) : j.val≠3 → j.val≠6 →
        (beginWord a b).testBit j.val=(beginWord c d).testBit j.val := by
      decide +revert +kernel
    exact e a b c d ⟨i.toNat,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  · rfl

theorem launched (a b : Bool) (r : Row) : Live (enter (beginRow a b r)) (!a,!b) := by
  have h : LeftEq (beginRow a b r) (starter.load stock.tape) := fun _ hi => if_pos hi
  obtain ⟨u,v⟩ := readied starterSafe h
  refine ⟨v,?_⟩
  have s : Has (beginRow a b r) (-10) 10 34 := u
  have t : Has (beginRow a b r) 0 10 (beginWord a b) := by
    intro i hi
    rw [beginRow,if_neg (by omega),if_pos (by omega)]
    simp
  have e (a b : Bool) : agree 8 (evolve (join 1 10 34 (beginWord a b)) 6) (row (!a,!b))=true :=
    by decide +revert +kernel
  have out := ((s.append t).after (m:=8) 6 (by decide)).replace (Nat.le_refl _) (e a b)
  intro i hi
  rw [out i hi]
  change run (beginRow a b r) 6 (-10+6+i)=run (beginRow a b r) 6 (0+i+6-10)
  congr 1
  omega

theorem fromStart (a b : Bool) (r : Row) (k : Nat) :
    let x := beginRow a b r
    (run x (6+26*k) (-1-12*(k:Int)),run x (6+26*k) (3-12*(k:Int)))=states (!a,!b) k := by
  have z := (launched a b r).report k
  have e : enter (beginRow a b r)=fun i => run (beginRow a b r) 6 (i-4) := by
    funext i
    change run _ 6 (i+6-10)=_
    congr 1
    omega
  rw [e,Recurrent.translate,Recurrent.translate,← run_add] at z
  dsimp only
  rwa [show 3-12*(k:Int)-4= -1-12*k by omega,show 7-12*(k:Int)-4=3-12*k by omega] at z

theorem firstUse (a b : Bool) (r : Row) :
    let x := beginRow a b r
    (run x 6 (-1),run x 6 3)=(!a,!b) ∧
    (run x 32 (-13),run x 32 (-9))=(a || b,!a) := by
  have e (a b : Bool) : states (!a,!b) 1=(a || b,!a) := by decide +revert +kernel
  exact ⟨fromStart a b r 0,(fromStart a b r 1).trans (e a b)⟩

end Rule30.DoubleRelay.Reel.Nand
