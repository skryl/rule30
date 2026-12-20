import Rule30.GridRevisitVisitQuadPulseSpreadLoad

/-!
At every admitted visit, including visits long after the computation began, the generated wire can affect the next three data transfers and a later terminal marker. The latter leaves the specified next operand intact.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Recall
open Arithmetic (Agree)
open Twin.Stage

def Gate (x : Tape) (n r i : Nat) (h b c : Bool) (s : Tape) :=
  Running x n (lane (192+r) i+(2+0)) h ∧
  Agree (192+r) (drop (steps x 8) n) (Switch.board b c s)

variable {x s : Tape} {n k r i j : Nat} {h b c : Bool}

theorem Gate.installed (a : Gate x n r i h b c s) :
    Copy.Installed x n (lane (192+r) i) h b c true false := by
  refine ⟨by rw [Nat.add_comm];exact a.1,?_⟩
  have f := a.1
  rw [show lane (192+r) i+(2+0)=2+lane (192+r) i by omega] at f
  have m := a.2
  rw [Repeat.before,(first f).1] at m
  have d : Agree 42 (fillTrace (Dispatch.idle 8) (drop x n)) (Three.western (Copy.word b c true false)) := by
    have q : State (Copy.word b c true false) 2 (b,c) (true,false) := ready _ _ _ _
    exact fun j l => (m _ (by omega)).trans ((Switch.role b c s j l).trans ((raw q _ l).symm))
  have z := Zero.Cycle.undo d (Dispatch.idle 8)
  rw [Repeat.unpacked] at z
  exact z

theorem Gate.resume (a : Gate x n r i h b c s) (l : j≤i) :
    Gate (steps x (span (192+r) j)) n r (i-j) h b c s := by
  have f := a.1
  rw [show lane (192+r) i+(2+0)=lane (192+r) j+(2+lane (192+r) (i-j)) by
    unfold lane
    have z := Nat.mul_add (2^(192+r)) j (i-j)
    rw [Nat.add_sub_of_le l] at z
    omega] at f
  refine ⟨by rw [show lane (192+r) (i-j)+(2+0)=2+lane (192+r) (i-j) by omega];exact f.delay,?_⟩
  rw [←steps_add]
  exact fun t g => (turn f t g).trans (a.2 _ g)

theorem positive (r : Nat) (l : 0<i) : 24576≤lane (192+r) i := by
  have a : (24576:Nat)≤2^15 := by decide
  have b : (2:Nat)^15≤2^(192+r) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans a (Nat.le_trans b (Nat.le_mul_of_pos_right _ l))

theorem Gate.localRun (a : Gate x n r i h b c s) (hn : 2≤n) (l : 0<i) :
    let v := lane (192+r) i
    steps x 54 (n+39)=Copy.answer b c ∧
    Copy.Flow x n v 0 h b c (Copy.answer b c) ∧
    ∀z, Copy.Flow (set x n 54 39 z) n v 54 h b c z := by
  have u := positive r l
  have q := Copy.result a.installed u
  exact ⟨q.1,q.2,Copy.assigned a.installed hn u⟩

theorem Gate.release (a : Gate x n r i h b c s) (hn : 2≤n) :
    let y := steps x (span (192+r) i+152)
    Running y (n+192) 0 (writeC h b c) ∧ Agree r (drop y (n+192)) s := by
  have w := a.resume (j:=i) (by omega)
  rw [Nat.sub_self] at w
  have f : Running (steps x (span (192+r) i)) n 2 h := by
    have t := w.1
    rw [lane,Nat.mul_zero] at t
    exact t
  dsimp only
  rw [show span (192+r) i+152=span (192+r) i+8+144 by omega,
    steps_add,steps_add x (span (192+r) i)]
  exact short (Switch.receiver h b c s) hn (border f).2 w.2

theorem Gate.readback (a : Gate x n r i h b c s) (hn : 2≤n) (l : j<i) :
    let v := steps x (span (192+r) j)
    let t := span (192+r) (i-j)
    let m := lane (192+r) (i-j)
    steps v 54 (n+39)=Copy.answer b c ∧
    Copy.Flow v n m 0 h b c (Copy.answer b c) ∧
    ∀z, let q := set v n 54 39 z
        let y := steps q (t+98)
        Copy.Flow q n m 54 h b c z ∧
        Running y (n+192) 0 (z ^^ change h 0 b) ∧ Agree r (drop y (n+192)) s := by
  have w := a.resume (j:=j) (by omega)
  obtain ⟨g,e,f⟩ := w.localRun hn (by omega)
  have u := positive r (i:=i-j) (by omega)
  exact ⟨g,e,fun z => ⟨f z,handoff hn w.1 (by omega) w.2 z⟩⟩

end Quad.Pulse.Recall

end Rule30.Grid.Revisit.Visit
