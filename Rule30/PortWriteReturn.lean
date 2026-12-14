import Rule30.PortWriteEncoding

/-!
At any visit k, the entire current memory returns literally in
right-moving coordinates infinitely many times. These reappearances
run in parallel with subsequent writes at the left boundary.
-/
namespace Rule30.PortWrite
open Carrier

theorem limit.pad (w : List Bool) : limit (blankPad w) w.length := by
  intro i hi
  rw [blankPad,List.getElem?_eq_none hi]
  rfl

theorem limit.moving {m : Nat} {x : Row} (h : limit (read x) m) (t s : Nat) :
    limit (read (move x t s)) (m+(s+t)) := by
  intro i hi
  have a := congrFun (context x t s) (i-(s+t))
  rw [suffix,Nat.add_sub_of_le (by omega),(h.coasting _) _ (by omega)] at a
  exact a

theorem limit.recur {m : Nat} {x : Row} (h : limit (read x) m) (k : Nat) (j : Nat) :
    run x (k*HeadBoundary.power m) (↑j+1+↑(k*HeadBoundary.power m:Nat))=read x j := by
  have sup (i : Int) (le : 1+↑m≤i) : x i=false := by
    have eq := h (i-1).toNat (by omega)
    rw [read,show (↑(i-1).toNat:Int)+1=i by omega] at eq
    exact eq
  induction k with
  | zero => simp [read,run]
  | succ k ih =>
    rw [Nat.succ_mul]
    exact (HeadBoundary.returns m sup _ _ (by omega)).trans ih

variable {p : Script} {v : Bits} {m : Nat}

theorem limit.memory (h : limit v m) (p : Script) (k : Nat) :
    limit (PortWrite.memory p v k) (m+(reach p k+date p k)) := by
  have a : limit (read (start p v)) m := by rw [start,loaded];exact h
  rw [← (orbit p v k).2]
  exact a.moving _ _

/-- Literal replay on the original, undisturbed orbit. -/
theorem limit.replay (h : limit v m) (p : Script) (k n j : Nat) :
    let delay := n*HeadBoundary.power (m+(reach p k+date p k))
    run (start p v) (date p k+delay) (↑j+1-↑(reach p k)+↑delay) = PortWrite.memory p v k j := by
  have a := h.memory p k
  rw [← (orbit p v k).2] at a
  have b := a.recur n j
  rw [run_move,(orbit p v k).2] at b
  dsimp only
  rw [← b]
  congr 1
  omega

theorem launch (p : Script) (v : Bits) (k : Nat) :
    Agree 0 (move (start p v) (date p k) (reach p k)) ((p k).setup (tape p (k+1))) :=
  fun i hi => ((orbit p v k).1 _ hi).trans (supply _ _ i hi)

theorem gate (p : Script) (v : Bits) (k : Nat) :
    let t := date p k + (p k).wait
    let z := -(reach p k : Int)
    let c := p k
    let w := memory p v k
    run (start p v) t (z-1)=c.gate.1 ∧ run (start p v) t z=c.gate.2 ∧
    run (start p v) t (z+1)=c.sample w 0 ∧
    run (start p v) (t+1) z=c.bit w := by
  have f := Card.fire (launch p v k)
  simp only [run_move,(orbit p v k).2,Card.duration] at f
  dsimp only
  rw [show -(reach p k : Int)-1= -1-reach p k by omega,
    show -(reach p k : Int)+1=1-reach p k by omega, Nat.add_assoc]
  simpa only [Int.zero_sub] using f

theorem literal (p : Script) (v : Bits) (k i : Nat) (hi : i<(p k).word.length) :
    run (start p v) (date p (k+1)) (↑i+1-↑(reach p (k+1)))=(p k).word[i] := by
  have f := Card.fresh (launch p v k) i hi
  rw [move_add] at f
  exact f

end Rule30.PortWrite
