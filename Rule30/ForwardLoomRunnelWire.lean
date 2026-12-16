import Rule30.ForwardLoomRunnel

/-! Realize every command by exactly six stationary visits.
The automatic tail repeats the same probe forever. -/
namespace Rule30.ForwardLoom.Runnel
open HiddenTile.Holly (Phase data cost)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (Word)
open Plait (period6)

def issue (k : Key) : Feed := fun j => Spindle.Circuit.op (ops k)[j]!
def station : Option Key → Feed
  | none => Plait.six .probe
  | some k => issue k

def control (w : Script) : Feed := fun j => station (w[j/6]?) (j%6)
def Ready (x : Row) (w : Script) (i : Phase) := Aligned x (control w) 0 i
def row (w : Script) (i : Phase) := place (supply (control w) 0) i
def time (w : Script) := period6*w.length

set_option maxHeartbeats 7000000

theorem implemented (k : Key) (i : Phase) : state (issue k) 0 i 6=move k i := by
  cases k <;> decide +revert +kernel

theorem quiet (k : Key) (n : Fin 6) : cost (issue k n.val).pre<5 := by
  cases k <;> decide +revert +kernel

variable {x y : Row} {w v : Script} {i j : Phase} {n : Nat}

theorem loaded (w : Script) (i : Phase) : Ready (row w i) w i := initial _ _ _

theorem first (k : Key) (w : Script) (i : Phase) :
    state (control (k::w)) 0 i 6=move k i := by
  have e (j : Nat) (h : j≤6) :
      state (control (k::w)) 0 i j=state (issue k) 0 i j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [state,state,ih (by omega),control,Nat.zero_add,show j/6=0 by omega,
        show j%6=j by omega]
      rfl
  exact (e _ (Nat.le_refl _)).trans (implemented k i)

theorem Ready.next {k : Key} (g : Ready x (k::w) i) :
    Ready (run x period6) w (move k i) := by
  have e : Seven.shifted (control (k::w)) 6=control w := by
    funext j
    rw [Seven.shifted,control,control,show (6+j)/6=j/6+1 by omega,
      show (6+j)%6=j%6 by omega,List.getElem?_cons_succ]
  have h := Seven.rebased (Aligned.after g 6)
  rw [first,Nat.zero_add,e,orbit] at h
  exact h

theorem timeAdd (u v : Script) : time (u++v)=time u+time v := by
  rw [time,time,time,List.length_append,Nat.mul_add]

theorem Ready.after (g : Ready x (w++v) i) : Ready (run x (time w)) v (execute w i) := by
  induction w generalizing x i with
  | nil => rw [show time []=0 by rfl];exact g
  | cons k w ih =>
    rw [List.cons_append] at g
    rw [show time (k::w)=period6+time w by unfold time;rw [List.length_cons,Nat.mul_succ,Nat.add_comm],
      run_add,cons]
    exact ih g.next

theorem Ready.sample (g : Ready x w i) (r : Nat) (l : r≤7) : x ↑r=(data i).testBit r :=
  Plait.bit g r l

theorem earlier (w : Script) (q : n<6*w.length) : cost (control w n).pre<5 := by
  rw [control,List.getElem?_eq_getElem (by omega),station]
  exact quiet _ ⟨n%6,by omega⟩

theorem repeats (w : Script) : Repeats (control w) (6*w.length) 6 := by
  refine ⟨by decide,fun j l => ?_⟩
  rw [control,control,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega),
    Nat.add_mod_right]

theorem exterior (w : Script) : ∃a d,0<d ∧ ∀i,HiddenTile.Birch.Exterior (row w i) a d := by
  obtain ⟨a,d,l,_,h⟩ := (repeats w).exterior
  refine ⟨a,d,l,fun i k => ?_⟩
  rw [row,place,place,if_pos (by omega),if_pos (by omega),h k]

theorem Ready.early (g : Ready x w i) (l : n<time w) :
    ¬found x n ∧ ¬detector.fires (run x n) := by
  have h : ¬found x n := by
    intro a
    obtain ⟨k,e,b⟩ := (Aligned.decode g n).mp a
    have q : k<6*w.length := by unfold time period6 at l;unfold anchor period at e;omega
    exact (Nat.ne_of_lt (earlier w q)) b.1
  exact ⟨h,fun u => h (confirmed u)⟩

theorem Ready.same (g : Ready x w i) (h : Ready y w j) (l : n<time w) :
    run x n sensor=run y n sensor := by
  apply Aligned.trace g h
  intro k e
  have q : k<6*w.length := by unfold time period6 at l;unfold period at e;omega
  exact iff_of_false (fun u => (Nat.ne_of_lt (earlier w q)) u.1)
    (fun u => (Nat.ne_of_lt (earlier w q)) u.1)

end Rule30.ForwardLoom.Runnel
