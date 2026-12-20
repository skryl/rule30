import Rule30.LampStopBorrowSingle

/-!
The fitted operand strip at a cut equals a fresh installation of
the remaining operand, site for site. This statement concerns the
actual intermediate row. It does not require reloading that row.
-/
namespace Rule30.LampStop.Borrow
open Diagonal (Digit Tape undo)
open Diagonal.Packets (readAt recover recover_read inward)
open Diagonal.Sections (drop)

private theorem same_recover {a b : Tape} {m : Nat} (e : ∀i,i<m → a i=b i)
    (k t : Nat) (l : k+t<m) : recover a k t=recover b k t := by
  induction k generalizing t with
  | zero => exact e t (by omega)
  | succ k ih =>
    rw [recover,recover,inward,inward,drop,drop,Nat.add_comm 1,undo,undo,
      ih (t+1) (by omega),ih t (by omega)]

theorem same_strip {x y : Row} {j : Int} {v : List Digit}
    (h : Reads x (j-1) 0 v) (a : Reads y (j-1) 0 v)
    (i : Int) (l : j-2*↑v.length≤i) (r : i<j) : x i=y i := by
  let k := (j-1-i).toNat/2
  have e (t : Nat) (b : t<v.length) : readAt x (j-1) t=readAt y (j-1) t := by
    simpa using (h t b).trans (a t b).symm
  have f := same_recover e k 0 (by unfold k;omega)
  rw [recover_read,recover_read] at f
  simp only [readAt,run,Int.natCast_zero,Int.sub_zero,Prod.mk.injEq] at f
  by_cases b : i=j-1-2*k
  · rw [b];exact f.2
  have c : i=j-1-2*k-1 := by unfold k at *;omega
  rw [c];exact f.1

theorem installed {x : Row} {j : Int} {v : List Digit} {q : Digit}
    (h : Reads x (j-1) 0 v) (a : readAt x (j+1) 0=q) :
    x=setup j x q v := by
  funext i
  by_cases b : j-2*↑v.length≤i ∧ i<j
  · exact same_strip h (operands j x q v) i b.1 b.2
  have e : (x j,x (j+1))=q := by simpa [readAt,run] using a
  rw [setup,if_neg b,←e]
  split
  · subst i;rfl
  split
  · subst i;rfl
  rfl

theorem later (x : Row) (i : Int) (t n : Nat) :
    readAt (run x t) (i-t) n=readAt x i (t+n) := by
  rw [readAt,readAt,run_add]
  congr 2 <;> omega

theorem remainder {x : Row} {j : Int} {u v : List Digit}
    (h : Reads x (j-1) 0 (u++v)) :
    Reads (run x u.length) (j-↑u.length-1) 0 v := by
  intro n l
  rw [Nat.zero_add,show j-↑u.length-1=j-1-↑u.length by omega,later]
  have a := h (u.length+n) (by simp [l])
  simpa only [Nat.zero_add,List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left] using a

namespace Single

variable {x : Row} {j : Int} {g : Bool} {u w : List Bool}

theorem remaining (a : Reads x (j-1) 0 (program (u++w))) :
    Reads (run x (3*u.length)) (j-↑(3*u.length:Nat)-1) 0 (program w) := by
  rw [program_append] at a
  simpa only [program_length] using remainder a

theorem boundary (h : Reads x (j+1) 0 (emit g (u++w))) :
    readAt (run x (3*u.length)) (j-↑(3*u.length:Nat)+1) 0=(false,last g u) := by
  rw [emit_append] at h
  have e := h (3*u.length) (by simp;omega)
  rw [Nat.zero_add,List.getElem_append_left (by simp),final_pair] at e
  rw [show j-↑(3*u.length:Nat)+1=j+1-↑(3*u.length:Nat) by omega,later]
  exact e

theorem restart (a : Reads x (j-1) 0 (program (u++w)))
    (b : readAt x (j+1) 0=(false,g)) :
    run x (3*u.length)=load (j-↑(3*u.length:Nat)) (run x (3*u.length)) (last g u) w :=
  installed (remaining a) (boundary (execute a b))

theorem cut (j : Int) (x : Row) (g : Bool) (u w : List Bool) :
    let y := run (load j x g (u++w)) (3*u.length)
    y=load (j-↑(3*u.length:Nat)) y (last g u) w :=
  restart (operands j x (false,g) (program (u++w)))
    (ports j x (false,g) (program (u++w)))

end Single
end Rule30.LampStop.Borrow
