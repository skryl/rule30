import Rule30.ForwardResume
import Rule30.ForwardWords
import Rule30.ForwardCausal
import Rule30.ForwardReplay
import Rule30.ForwardEncoding
import Rule30.ForwardRun

/-!
An expanding array of raw register pairs. All earlier windows reappear
and execute together. One more pair receives the most recent output.
See FORWARD_ARRAY.md.
-/
namespace Rule30.Twin.Dual.Bank
open RingScan

theorem machine (s : Wall) (f : List Bool → Task) (w : List Bool) (n : Nat) :
    let u := f w
    let D := u.initial.length
    let x := (s.encoding f).row w
    let point (m r j : Nat) := run x (stamp D m r) ((stamp D m r:Int)-↑j)
    let pair (m i : Nat) := ports (point m 0) (start D i)
    let answer (i : Nat) := ports (point n 6) (start D i+70)
    stamp D n 0<stamp D n 2 ∧ stamp D n 2<stamp D n 6 ∧
    stamp D n 6<stamp D (n+1) 0 ∧
    (∀ i≤D+n,
      let p := pair n i
      p=valueAt D u.data u.program i ∧
      point n 2 (start D i+32)=(p.a ^^ p.b) ∧
      point n 2 (start D i+34)=p.a ∧
      answer i=opcode D u.program i p ∧ pair (n+1) i=p) ∧
    pair (n+1) (D+n+1)=answer (D+n) := by
  dsimp only
  rw [s.row_eq]
  let u := f w
  let D := u.initial.length
  have obs (m r : Nat) :
      (fun j : Nat => run (row u.tape) (stamp D m r) ((stamp D m r:Int)-↑j))=
      frame D u.tape m r := funext (fun j => (physical _ _ _ _ _).symm)
  rw [obs n 0,obs n 6,obs (n+1) 0]
  refine ⟨Nat.lt_trans (local_order D n 0) (local_order D n 1),
    Nat.lt_of_lt_of_le (local_order D n 2)
      (chronology D (Nat.le_refl _) (by unfold count;omega)),interval D n,?_,?_⟩
  · intro i h
    change i≤D+n at h
    obtain ⟨a,b,c,d⟩ := operate D u.data u.program h
    rw [← physical,← physical]
    change ports (frame D u.tape n 0) (start D i)=_ at a
    rw [a]
    exact ⟨rfl,b,c,d,(active D u.data u.program (by omega : i≤D+(n+1))).read⟩
  have z := (allocate D u.data u.program (Nat.le_refl n)).1
  rw [Nat.add_assoc,edge,edge]
  exact z

theorem physical_probe (D : Nat) (v : Nat → Pair) (f : Nat → Update) (n : Nat)
    (i : Int) :
    row (probe D v f n) i=
    if i= -(↑(base D n+32):Int) then false
    else run (row (seed D v f)) (stamp D n 2) (i+↑(stamp D n 2)) := by
  rw [← RingScan.saved,probe,frame,row,row]
  by_cases h : i>0
  · rw [if_pos h,if_neg (by omega),if_pos h]
  rw [if_neg h,if_neg h,replace]
  split <;> split <;> first | rfl | omega

end Rule30.Twin.Dual.Bank
