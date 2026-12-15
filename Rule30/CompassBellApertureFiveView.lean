import Rule30.CompassBellApertureFive

/-!
Physical register views between two parts of a running program.
These checkpoints are observations only. The alarm is still armed
at the same two stationary cells at every tick.
-/
namespace Rule30.Watched.Control.Motion.Quint

open Store FeedRail

def View (s : Row) (site : Nat) (i : State) :=
  ∀ k : Nat, k<112 → s (↑site+1+↑k)=(word i).testBit k

theorem checkpoint {x : Nat} {m : Program} {i : State}
    (a : legal m x=true) (b : Holds (result m x) i)
    (n : Program) (ops : List Instruction) :
    View (run (full (m++n) x ops) (time m)) (distance (time (m++n))+width n) i := by
  intro k hk
  rw [full,load,moved,part a,start,shift,shift,
    show ∀ r s : Nat, (↑(r+s) : Int)+1+↑k-↑r-↑s=1+↑k by intros;omega,
    Control.right]
  exact Match.same b k hk

theorem text_append (as bs : List Pulse.Five.Op) :
    text (as++bs)=text bs++text as := by
  induction as with
  | nil => simp [text]
  | cons a as ih => rw [List.cons_append,text,ih,text,List.append_assoc]

theorem visits {x : Nat} {i : State} (h : Has x i) (as bs : List Pulse.Five.Op)
    (ops : List Instruction) :
    View (run (full (text (as++bs)) x ops) (4080*bs.length))
      (12*(2720*(as++bs).length+2)+1536*as.length) (label (Pulse.Five.perm bs i)) := by
  obtain ⟨u,v⟩ := run_ok h bs
  have p := checkpoint u v (text as) ops
  rw [←text_append,(size bs).2,(size as).1,(size (as++bs)).2,
    show ∀ k : Nat, distance (4080*k)=12*(2720*k+2) by
      intro k; unfold distance Twelve.Guard.countFor; omega] at p
  exact p

theorem site {α : Type} {f : Pulse.Five.Formula α} {v : α → Bool}
    {as bs : List Pulse.Five.Op} (h : source f v=as++bs) :
    View (run (row f v) (4080*bs.length))
      (12*(2720*count f+2)+1536*as.length) (label (Pulse.Five.perm bs 0)) := by
  have d : count f=(as++bs).length := by rw [←h,source,List.length_map,count]
  rw [row,machine,h,d]
  exact visits (initial_word 0) as bs []

end Rule30.Watched.Control.Motion.Quint
