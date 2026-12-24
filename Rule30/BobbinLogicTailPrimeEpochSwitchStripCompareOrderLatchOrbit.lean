import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchTape

/-! Fixed exteriors, the full sequence of writes and a specific
two-comparison program on the original physical orbit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
open Carrier (Agree ray)

private theorem rewind {x : Row} {k : Nat} (n : Nat)
    (h : Far (ray x n) k (8*↑n)) : Far x (k+15*n) 0 := by
  induction n generalizing k with
  | zero =>
    rw [show ray x 0=x by funext i;simp [ray,Rule30.run],Int.natCast_zero,Int.mul_zero] at h
    exact h
  | succ n ih =>
    rw [Carrier.add,show (8:Int)*↑(n+1:Nat)=8*↑n+8 by omega] at h
    rw [show k+15*(n+1)=k+15+15*n by omega]
    exact ih (earlier h)

theorem west (cs : List Cell) (q s : Bool) (i : Nat) (l : 14+15*launch cs≤i) :
    row cs q s (-↑i)=wall (-↑i) := by
  have a : Agree 0 (shift (ray (row cs q s) (launch cs)) (place cs)) terminal :=
    (arrives cs q s).1.1
  have f : Far (ray (row cs q s) (launch cs)) 14 (8*↑(launch cs)) := by
    intro j b
    have r := a (-↑j-place cs) (by unfold place;omega)
    rw [shift,show place cs+(-↑j-place cs)= -↑j by omega,terminal,
      if_neg (by unfold place;omega)] at r
    have k := aligned cs
    exact r.trans (periodic _ _ (by unfold launch place;omega))
  have z := rewind _ f i l
  simpa only [Int.zero_sub] using z

private theorem encode {x : Row} {n : Nat} {r : Int} {q s : Bool}
    (h : ready (shift (ray x n) r) q s) : acts x n r q s := by
  have a := write h
  simp only [acts,translate,←Carrier.add,shift,Nat.zero_add,Nat.add_zero,Int.zero_add] at a
  exact a

theorem along {x : Row} {n : Nat} {r : Int} {q s : Bool}
    (h : ready (shift (ray x n) r) q s) (m : Nat) :
    let u := state q s m
    acts x (n+5*m) (r+2*↑m) u.1 u.2 := by
  have g := forever h m
  rw [Wake.view,translate,←Carrier.add] at g
  have a : ∀y : Row,∀i j : Int, shift (shift y i) j=shift y (i+j) := by
    intro y i j
    funext k
    simp only [shift,Int.add_assoc]
  rw [a] at g
  exact encode g

theorem live (cs : List Cell) (q s : Bool) (m : Nat) :
    let u := state (eval q cs) s m
    acts (row cs q s) (launch cs+5*m) (place cs+2*↑m) u.1 u.2 :=
  along (arrives cs q s) m

def tests (a b c d : Nat) := [Order.compare a b,Order.write c d false]

theorem result (a b c d : Nat) :
    eval false (tests a b c d)=(decide (a≤b) && decide (d<c)) := by
  change (Order.write c d false).next ((Order.compare a b).next false)=_
  rw [compareNext,writeNext,Bool.false_xor]

theorem control (a b c d : Nat) (s : Bool) :
    let cs := tests a b c d
    let q := decide (a≤b) && decide (d<c)
    let x := row cs false s
    acts x (launch cs) (place cs) q s ∧
    acts x (launch cs+5) (place cs+2) (!q) (s ^^ q) := by
  have h := arrives (tests a b c d) false s
  rw [result] at h
  exact ⟨encode h,along h 1⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
