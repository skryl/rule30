import Rule30.CompassBellCrestTempoGate

/-! A recurring physical NAND at a nine-tick interval. The current
literal is unrestricted, including a single-site intervention. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Gate.Stock
open Turn (Present path pathStep)
set_option exponentiation.threshold 1000

def stamp : Nat :=
  0x1811feae245fafd4cca6901470842217dd3fe9fe5173998140aeef75f06d339cee608b805c07b639dd86c3444228314bb9ce4763b1818c11269c8994caddced8b6f11ce7d2693585ac77f5cfbdeef488e49b24374e70bf5fa9994d2028e108442fba7fd
def full (b : Bool) := if b then stamp else stamp%2^792
def bank (s b : Bool) := (803,2^793*word s+full b)

theorem shape (b : Bool) :
    full b<2^793 ∧ full b >>> 777=packet b ∧ (full b).testBit 792=b ∧
    full b%2^792=stamp%2^792 := by
  cases b <;> decide +kernel

theorem seam : stamp%2^18=(stamp >>> 647)%2^18 := by decide +kernel

theorem checked (s b : Bool) :
    777≤(path (bank s b) 9).1 ∧
    (path (bank s b) 9).2%2^777=stamp >>> 16 := by
  cases s <;> cases b <;> decide +kernel

def Live (x : Row) (j : Int) (s b : Bool) :=
  Strip x j 10 (word s) ∧ Strip x (j-793) 793 (full b) ∧ ∀i<j-128,x (i-647)=x i

variable {x : Row} {j : Int} {s b : Bool}

theorem overlap (i : Nat) (hi : i<18) :
    stamp.testBit i=stamp.testBit (647+i) := by
  have g := congrArg (fun v : Nat => v.testBit i) seam
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true hi,
    Bool.true_and] using g

theorem Live.back (p : Live x j s b) (t : Nat) (i : Int) (hi : i+↑t<j-128) :
    run x t (i-647)=run x t i := by
  induction t generalizing i with
  | zero => exact p.2.2 _ (by omega)
  | succ t ih =>
    rw [run,step,step,show i-647-1=i-1-647 by omega,show i-647+1=i+1-647 by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Live.last (p : Live x j s b) : Strip x (j-16) 16 (packet b) := by
  intro i hi
  rw [←(shape b).2.1,Nat.testBit_shiftRight,show j-16+↑i=j-793+↑(777+i) by omega]
  exact p.2.1 _ (by omega)

theorem Live.control (p : Live x j s b) : x (j+8)=s := signal p.1

theorem Live.literal (p : Live x j s b) : x (j-1)=b := by
  rw [show j-1=j-793+↑(792:Nat) by omega,p.2.1 _ (by decide),(shape b).2.2.1]

theorem Live.state (p : Live x j s b) :
    Strip (run x 9) (j-7) 10 (word (nand s b)) := by
  have z : Present x (j-16) 0 (input s b) := by
    rw [Present,Ruler.origin]
    exact Pace.join (l:=16) p.last p.1 (Gate.checked s b).1
  have g := pathStep z 9
  rw [Present] at g
  have w := (Gate.checked s b).2.2
  have h := g.trim (m:=10) (q:=word (nand s b)) w.1 w.2
  intro i hi
  have r := h i hi
  rwa [Ruler.frame,show j-16+↑i+↑(9:Nat)=j-7+↑i by omega] at r

theorem Live.core (p : Live x j s b) :
    Strip (run x 9) (j-784) 777 (stamp >>> 16) := by
  have z : Present x (j-793) 0 (bank s b) := by
    rw [Present,Ruler.origin]
    exact Pace.join (l:=793) p.2.1 p.1 (shape b).1
  have g := pathStep z 9
  rw [Present] at g
  have h := g.trim (checked s b).1 (checked s b).2
  intro i hi
  have r := h i hi
  rwa [Ruler.frame,show j-793+↑i+↑(9:Nat)=j-784+↑i by omega] at r

theorem Live.window (p : Live x j s b) :
    Strip (run x 9) (j-7-793) 793 stamp := by
  intro i hi
  by_cases e : i<16
  · have f := p.back 9 (j-7-793+↑i+647) (by omega)
    rw [Int.add_sub_cancel] at f
    have h := p.core (631+i) (by omega)
    rw [Nat.testBit_shiftRight,show 16+(631+i)=647+i by omega] at h
    rw [f,overlap _ (by omega),show j-7-793+↑i+647=j-784+↑(631+i) by omega,h]
  have h := p.core (i-16) (by omega)
  rw [Nat.testBit_shiftRight,show 16+(i-16)=i by omega,
    show j-784+↑(i-16)=j-7-793+↑i by omega] at h
  exact h

theorem Live.next (p : Live x j s b) : Live (run x 9) (j-7) (nand s b) true := by
  refine ⟨p.state,p.window,?_⟩
  intro i hi
  by_cases e : i+9<j-128
  · exact p.back _ _ e
  let k := (i-j+153).toNat
  have h := (p.window k (by unfold k;omega)).trans (overlap k (by unfold k;omega))
  have f := p.window (647+k) (by unfold k;omega)
  rw [show j-7-793+↑k=i-647 by unfold k;omega] at h
  rw [show j-7-793+↑(647+k)=i by unfold k;omega] at f
  exact h.trans f.symm

end Rule30.HiddenTile.Difference.Pivot.Tempo.Gate.Stock
