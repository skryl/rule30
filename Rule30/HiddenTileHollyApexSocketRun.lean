import Rule30.HiddenTileHollyApexSocketPeriod

/-! Raw four-cell inputs, raw four-cell readouts. The initialization
adapter takes 4,714 ticks before the stationary computation begins. -/
namespace Rule30.TagRelay.Apex.Bank.Socket
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (line)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Logic (pair)

theorem identity (y r : Row) (v : Nibble) :
    let x := board y r v
    label (x 1954) (x 1955) (x 1958) (x 1961)=v := by
  have z := pins y r v
  dsimp only
  rw [z.1,z.2.1,z.2.2.1,z.2.2.2]
  exact (by decide +kernel : ∀i : Nibble,label (a i) (b i) (c i) (d i)=i) _

theorem faithful (r : Row) (v : Nibble) (k : Nat) :
    let x := board control r v
    let m := label (x 1954) (x 1955) (x 1958) (x 1961)
    line source (queue m) (5*k)=queue (decode (run x (delay+(period*k+663)))) := by
  dsimp only
  rw [identity control r v,decoded (shifts r v k),sourceRun]

theorem tapped (p q : Bool) (r : Row) :
    let x := board Gate.control r (label false false p q)
    x 1954=false ∧ x 1955=false ∧ x 1958=p ∧ x 1961=q ∧
    run x 46085 (-365)=Gate.nand (x 1958) (x 1961) ∧
    run x 86793 (-365)=Gate.nand (run x 46085 (-361)) (run x 46085 (-365)) ∧
    run x 86793 (-518)=p ∧ run x 86793 (-458)=q ∧
    run x 86793 (-361)=run x 46085 (-365) := by
  let v := label false false p q
  let x := board Gate.control r v
  have g : Gate.Loaded (run x delay) v := enters _ _ _
  have z := pins Gate.control r v
  have u := independent false false p q
  have h := Gate.cascade p q g
  simp only [Gate.row,←run_add] at h
  have j := independent false p q (Gate.nand p q)
  have k := independent p q (Gate.nand p q) (Gate.nand q (Gate.nand p q))
  have n : run x 46085 (-365)=Gate.nand p q := h.1.2.2.2.1.trans j.2.2.2
  refine ⟨z.1.trans u.1,z.2.1.trans u.2.1,z.2.2.1.trans u.2.2.1,z.2.2.2.trans u.2.2.2,
    ?_,h.2.2,h.2.1.1.trans k.1,h.2.1.2.1.trans k.2.1,
    (h.2.1.2.2.1.trans k.2.2.1).trans n.symm⟩
  apply n.trans
  change Gate.nand p q=Gate.nand (board Gate.control r v 1958) (board Gate.control r v 1961)
  rw [z.2.2.1.trans u.2.2.1,z.2.2.2.trans u.2.2.2]

theorem predicate (p q : Bool) (r : Row) :
    run (board Gate.control r (label false false p q)) 46085 (-365)=true ↔
      ∃k,line source (pair p q) k=[] := by
  have h := Gate.sourceNand p q
    (enters Gate.control r (label false false p q))
  rw [Gate.row,←run_add] at h
  exact h

end Rule30.TagRelay.Apex.Bank.Socket
