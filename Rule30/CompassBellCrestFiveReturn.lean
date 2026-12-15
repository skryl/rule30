import Rule30.CompassBellCrestFiveStock

namespace Rule30.HiddenTile.Difference.Pivot.Five.Stock
open Turn (Present pathStep)

def Supply (x : Row) (j : Int) (b : Bool) (q : Q) :=
  Strip x j 5 (word q) ∧ Strip x (j-13288) 13288 (stamp b) ∧
  ∀i<j-1024,x (i-12238)=x i

variable {x : Row} {j : Int} {q : Q} {b : Bool}

theorem overlap (b : Bool) (i : Nat) (hi : i<26) :
    (stamp b).testBit i=(stamp b).testBit (12238+i) := by
  have g := congrArg (fun v : Nat => v.testBit i) (shape b).2.1
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true hi,
    Bool.true_and] using g

theorem Supply.back (p : Supply x j b q) (t : Nat) (i : Int) (hi : i+↑t<j-1024) :
    run x t (i-12238)=run x t i := by
  induction t generalizing i with
  | zero => exact p.2.2 _ (by omega)
  | succ t ih =>
    rw [run,step,step,show i-12238-1=i-1-12238 by omega,show i-12238+1=i+1-12238 by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Supply.packet (p : Supply x j b q) : Strip x (j-19) 19 (packet b) := by
  intro i hi
  rw [←(shape b).2.2,Nat.testBit_shiftRight,show j-19+↑i=j-13288+↑(13269+i) by omega]
  exact p.2.1 _ (by omega)

theorem Supply.state (p : Supply x j b q) :
    Strip (run x 13) (j-6) 5 (word (move b q)) := by
  have f := p.packet
  have z : Present x (j-19) 0 (input b q) := by
    rw [Present,Ruler.origin];exact Pace.join (l:=19) f p.1 (Five.checked b q).1
  have g := pathStep z 13
  rw [Present] at g
  have w := (Five.checked b q).2.2
  have h := g.trim (m:=5) (q:=word (move b q)) w.1 w.2
  intro i hi
  have r := h i hi
  rwa [Ruler.frame,show j-19+↑i+↑(13:Nat)=j-6+↑i by omega] at r

set_option exponentiation.threshold 14000 in
theorem Supply.core (p : Supply x j b q) :
    Strip (run x 13) (j-13275) 13269 (stamp b >>> 19) := by
  have z : Present x (j-13288) 0 (bank b q) := by
    rw [Present,Ruler.origin]
    exact Pace.join (l:=13288) p.2.1 p.1 (shape b).1
  have g := pathStep z 13
  rw [Present] at g
  have h := g.trim (checked b q).1 (checked b q).2
  intro i hi
  have r := h i hi
  rwa [Ruler.frame,show j-13288+↑i+↑(13:Nat)=j-13275+↑i by omega] at r

theorem Supply.window (p : Supply x j b q) :
    Strip (run x 13) (j-6-13288) 13288 (stamp b) := by
  intro i hi
  by_cases e : i<19
  · have f := p.back 13 (j-6-13288+↑i+12238) (by omega)
    rw [Int.add_sub_cancel] at f
    have h := p.core (12219+i) (by omega)
    rw [Nat.testBit_shiftRight,show 19+(12219+i)=12238+i by omega] at h
    rw [f,overlap _ _ (by omega),show j-6-13288+↑i+12238=j-13275+↑(12219+i) by omega,h]
  have h := p.core (i-19) (by omega)
  rw [Nat.testBit_shiftRight,show 19+(i-19)=i by omega,
    show j-13275+↑(i-19)=j-6-13288+↑i by omega] at h
  exact h

theorem Supply.next (p : Supply x j b q) :
    Supply (run x 13) (j-6) b (move b q) := by
  refine ⟨p.state,p.window,?_⟩
  intro i hi
  by_cases e : i+13<j-1024
  · exact p.back _ _ e
  let k := (i-j+1056).toNat
  have h := (p.window k (by unfold k;omega)).trans (overlap b k (by unfold k;omega))
  have f := p.window (12238+k) (by unfold k;omega)
  rw [show j-6-13288+↑k=i-12238 by unfold k;omega] at h
  rw [show j-6-13288+↑(12238+k)=i by unfold k;omega] at f
  exact h.trans f.symm

end Rule30.HiddenTile.Difference.Pivot.Five.Stock
