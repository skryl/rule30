import Rule30.GridRevisitVisitQuadPulseRecall

/-!
A single change to the live result passes through a full orbit of the pulse action. At any later contact the wire carries the assigned bit, flipped by B only on low-marker exhaustion, and every other cell in the requested finite region is untouched.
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

variable {x y s : Tape} {n k i r d : Nat} {b c h : Bool}

theorem prior (e : Agree k x y) (t : Nat) : Agree k (passes x t) (passes y t) := by
  induction t with
  | zero => exact e
  | succ t ih => exact RingScan.same_prefix ih

theorem forward (hn : 2≤n) (a : Running x n (lane k i+(2+d)) h)
    (l : 0<lane k i) (e : Agree 39 (drop (steps x 8) n) (Switch.board b c s)) (z : Bool) :
    Agree (n+k) (steps (set x n 54 39 z) (span k i))
      (set x n (span k i+54) 39 (z ^^ change h d b)) := by
  let y := passes (set x n 54 39 z) 54
  have h0 : Agree (n+39) (steps x 54) (set x n 54 39 z) :=
    fun _ v => (if_neg (Nat.ne_of_lt v)).symm
  have g : Agree (n+39) x y := by
    have f := prior h0 54
    rw [reverse_cancel] at f
    exact f
  have f : Running y n (lane k i+(2+d)) h :=
    ShortGate.ahead hn a (fun j v => g _ (by omega))
  have d : Agree 39 (drop (steps y 8) n) (Switch.board b c s) :=
    fun j v => (same g 8 (n+j) (by omega)).symm.trans (e _ v)
  have v : steps y 54=set x n 54 39 z := RingScan.cancel _ _
  rw [←v,←steps_add,Nat.add_comm 54]
  intro j w
  by_cases p : j<n+39
  · rw [set,RingScan.replace,if_neg (Nat.ne_of_lt p)]
    exact (same g _ _ p).symm
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt p)
  rw [read hn f l d r (by omega),v]
  by_cases p : r=0
  · subst r;simp [set,RingScan.replace]
  rw [if_neg p,show set x n 54 39 z (n+39+r)=steps x 54 (n+39+r) from if_neg (by omega),
    set,RingScan.replace,if_neg (by omega),read hn a l e r (by omega),if_neg p]

theorem handoff (hn : 2≤n) (a : Running x n (lane (192+r) i+(2+0)) h)
    (l : 0<lane (192+r) i)
    (e : Agree (192+r) (drop (steps x 8) n) (Switch.board b c s)) (z : Bool) :
    let t := span (192+r) i
    let y := steps (set x n 54 39 z) (t+98)
    Running y (n+192) 0 (z ^^ change h 0 b) ∧ Agree r (drop y (n+192)) s := by
  let t := span (192+r) i
  let u := steps x (t+8)
  let v := Rec.concat u n (Switch.board b c s)
  have f : Future u n (edge h) := by
    unfold u t span
    rw [steps_add];exact (border a.delay).2
  have g : Agree (n+(192+r)) u v := by
    intro j p
    by_cases h : j<n
    · exact (if_pos h).symm
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    change drop u n d=drop v n d
    rw [show drop v n=Switch.board b c s from Rec.tail _ _ _]
    exact (turn a d (by omega)).trans (e _ (by omega))
  have w := Race.Guard.agree (y:=v) hn f (fun j p => g j (by omega))
  obtain ⟨m,q⟩ := Switch.receive hn w (Rec.tail u (Switch.board b c s) n) (z ^^ change h 0 b)
  have y := agreement g n 46 39 (z ^^ change h 0 b)
  have o : set u n 46 39 (z ^^ change h 0 b)=set x n (t+54) 39 (z ^^ change h 0 b) := by
    unfold set u;rw [←steps_add,show t+8+46=t+54 by omega]
  rw [o] at y
  have z0 := forward (b:=b) (c:=c) (s:=s) hn a l (fun j p => e _ (by omega)) z
  have z1 : Agree (n+(192+r)) (steps (set x n 54 39 z) t)
      (set v n 46 39 (z ^^ change h 0 b)) := fun j p => (z0 j p).trans (y j p)
  have z2 := same z1 98
  dsimp only
  rw [steps_add]
  refine ⟨ShortGate.ahead (by omega) m (fun j p => (z2 _ (by omega)).symm),?_⟩
  rw [←q]
  exact fun j p => z2 _ (by omega)

end Quad.Pulse.Recall

end Rule30.Grid.Revisit.Visit
