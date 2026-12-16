import Rule30.PentaSpliceChimeVerdict

/-! A single intervention is made on the generated wire itself.
The monitor moves by exactly the same five-cell rule before, during
and after the intervention, with no restart. -/
namespace Rule30.Penta.Splice.Chime
namespace Edit
open Center.Reverse (word)
set_option Elab.async false
variable {z : Tape} {d c : Bool} {i k t : Nat}

def film (z : Tape) (d : Bool) (i : Nat) (c : Bool) (t : Nat) : Row :=
  if t<65*i+13 then run (z.begin d) t else run (z.test d c i) (t-(65*i+13))

def reg (z : Tape) (d : Bool) (i : Nat) (c : Bool) : Nat → Bool
  | 0 => d
  | k+1 => result (z.code k).1 (if k=i then c else (z.code k).2 || reg z d i c k)

def seen (z : Tape) (d : Bool) (i : Nat) (c : Bool) (k : Nat) :=
  ((z.code k).1, if k=i then c else (z.code k).2 || reg z d i c k)

def frame (z : Tape) (d : Bool) (i : Nat) (c : Bool) (k t : Nat) : Row :=
  fun j => film z d i c (65*k+t) (j-27*↑k)

theorem same (g : k≤i) : reg z d i c k=z.stateAt d k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [reg,if_neg (by omega),ih (by omega),Tape.stateAt,op]

theorem fresh (g : k≤i) (h : t<13) :
    frame z d i c k t=run (walk (z.begin d) k) t := by
  funext j
  rw [frame,film,if_pos (by omega),position]

theorem free (a : k≠i) (l : t≤65) :
    frame z d i c k t=run (frame z d i c k 0) t := by
  funext j
  unfold frame
  rw [Recurrent.translate,film,film]
  by_cases e : k<i
  · rw [if_pos (by omega),if_pos (by omega),←run_add,Nat.add_zero]
  rw [if_neg (by omega),if_neg (by omega),←run_add]
  congr 1;omega

theorem reset (z : Tape) (d : Bool) (i : Nat) (c : Bool) (t : Nat) :
    frame z d i c i (13+t)=run (edit (walk (z.begin d) i) c) t := by
  have a : edit (walk (z.begin d) i) c=(fun j => z.test d c i (j-27*↑i)) := by
    funext j
    rw [edit,Tape.test,position]
    split <;> rename_i h <;> first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
  funext j
  rw [frame,a,Recurrent.translate,film,if_neg (by omega)]
  congr 1;omega

theorem active (z : Tape) (d : Bool) (i : Nat) (c : Bool) (k : Nat) :
    z.live (frame z d i c k 0) k (reg z d i c k) := by
  induction k with
  | zero =>
    rw [fresh (by omega) (by decide),run,reg]
    exact z.runAt d 0
  | succ k ih =>
    have e : frame z d i c (k+1) 0=fun j => frame z d i c k 65 (j-27) := by
      funext j
      rw [frame,frame]
      congr 1 <;> omega
    rw [e,reg]
    by_cases g : k=i
    · subst k
      rw [if_pos rfl,show 65=13+52 by rfl,reset]
      exact (z.runAt d i).fork c
    rw [if_neg g,free g (by decide)]
    exact output ih.read

theorem exactFrame (z : Tape) (d : Bool) (i : Nat) (c : Bool) (k : Nat) (l : t<65) :
    Correct (frame z d i c k t) t := by
  by_cases q : k=i
  · subst k
    by_cases p : t<13
    · rw [fresh (by omega) p];exact before (z.runAt d i) p
    rw [show t=13+(t-13) by omega,reset]
    apply after (z.runAt d i) (by omega)
    intro j g
    rw [edit,if_neg (by omega)]
  rw [free q (by omega)]
  exact delimit (active z d i c k) l

theorem wires (z : Tape) (d : Bool) (i : Nat) (c : Bool) (k : Nat) :
    (frame z d i c k 13 (-17),frame z d i c k 13 (-4))=seen z d i c k := by
  by_cases q : k=i
  · subst k
    rw [show 13=13+0 by rfl,reset,run,seen,if_pos rfl,edit,edit,
      if_neg (by decide),if_pos rfl,mode (z.runAt d i).read]
  rw [free q (by decide),seen,if_neg q]
  obtain ⟨v,w,_⟩ := causal (active z d i c k).read
  exact Prod.ext w v

theorem synchronized (z : Tape) (d : Bool) (i : Nat) (c : Bool) :
    Sync (film z d i c) (seen z d i c) := by
  intro k
  refine ⟨?_,wires z d i c k⟩
  intro s l
  have r := exactFrame z d i c k l
  unfold frame at r
  simp only [Correct,translated] at r
  exact r

theorem invariant (z : Tape) (d : Bool) (i : Nat) (c : Bool) (t : Nat) :
    pointer (film z d i c) t=pointer (run (z.begin d)) t := by
  have h := (synchronized z d i c).track (t/65) (s:=t%65) (by omega)
  have f := (normal z d).track (t/65) (s:=t%65) (by omega)
  rw [Nat.div_add_mod] at h f
  exact h.trans f.symm

end Edit
end Rule30.Penta.Splice.Chime
