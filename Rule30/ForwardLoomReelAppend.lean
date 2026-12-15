import Rule30.ForwardLoomReelQueue
import Rule30.ForwardLoomReelEdit
import Rule30.ForwardLoomReelReturn

/-! The boundary between externally loading an appendant and
autonomous writing. An ordinary shift of even one slot keeps the
old end flag. Obtaining a longer queue in this format would require
that exact flag to have been set on the initial row. -/
namespace Rule30.ForwardLoom.Reel

variable {x : Row} {w : Word} {k n : Nat}

theorem State.slot (h : State x w) (n : Nat) : sense x (-↑n) (item w n) := by
  obtain ⟨f,s,rfl,g,q⟩ := h
  have r := g.read (-↑n)
  rwa [Int.neg_neg,q] at r

theorem State.fresh (h : State x w) : x (port (-↑w.length)-26)=false := by
  rw [(h.slot w.length).1,item,dif_neg (by omega),if_pos rfl]
  rfl

theorem State.used (h : State x w) (e : n<w.length) : x (port (-↑n)-26)=true := by
  rw [(h.slot n).1,item,dif_pos e]
  rfl

theorem State.original (h : State (run x (period*k)) w) (e : n<w.length) :
    x (port (-↑(n+k:Nat))-26)=true := by
  have g := h.used e
  obtain ⟨f,s,p,_,_⟩ := h
  rwa [noWrite p,show port (-↑n)-26-port k=port (-↑(n+k:Nat))-26 by unfold port;omega] at g

theorem State.noAppend (h : State x w) (l : k≤w.length) (v : Word) (e : v≠[]) :
    ¬ State (run x (period*k)) (w.drop k ++ v) := by
  intro q
  have s := q.original (n:=w.length-k) (by
    rw [List.length_append,List.length_drop]
    cases v
    · contradiction
    simp)
  rw [Nat.sub_add_cancel l,h.fresh] at s
  contradiction

def push (x : Row) (n : Nat) (b : Bool) :=
  writing (writing x (-↑n) (.data b)) (-↑(n+1:Nat)) .last

theorem item_push (w : Word) (b : Bool) (n : Nat) :
    item (w++[b]) n=
      if n=w.length+1 then .last else if n=w.length then .data b else item w n := by
  by_cases p : n=w.length
  · subst n;simp [item]
  by_cases q : n=w.length+1
  · subst n;simp [item]
  rw [if_neg q,if_neg p,item,item]
  by_cases t : n<w.length
  · rw [dif_pos (by simp;omega),dif_pos t,List.getElem_append_left t]
  rw [dif_neg (by simp;omega),dif_neg t,if_neg (by simp;omega),if_neg p]

theorem State.push (h : State x w) (b : Bool) : State (Reel.push x w.length b) (w++[b]) := by
  obtain ⟨f,s,rfl,g,q⟩ := h
  rw [Reel.push,overwrite,overwrite,Int.neg_neg,Int.neg_neg]
  refine ⟨_,_,rfl,(g.patch _ _).patch _ _,?_⟩
  intro n
  rw [replace,replace,q,item_push]
  simp only [Int.ofNat_inj]

theorem State.exclusive (h : State x w) {v : Word} (g : State (run x (period*k)) v) :
    k+v.length=w.length ∧ v=w.drop k := by
  have e := (g.endTime _).mpr rfl
  rw [←run_add,h.endTime] at e
  have l : k+v.length=w.length := by unfold period at e;omega
  refine ⟨l,?_⟩
  have a := h.after (k:=k) (by omega)
  apply List.ext_getElem
  · rw [List.length_drop];omega
  intro i u z
  have a₁ := g.slot i
  have a₂ := a.slot i
  rw [item,dif_pos u] at a₁
  rw [item,dif_pos z] at a₂
  exact a₁.2.symm.trans a₂.2

def feed (x : Row) (n : Nat) : Word → Row
  | [] => x
  | b::v => feed (push x n b) (n+1) v

theorem State.feed (h : State x w) (v : Word) :
    State (Reel.feed x w.length v) (w++v) := by
  induction v generalizing x w with
  | nil => simpa [Reel.feed]
  | cons b v ih =>
    have a := ih (h.push b)
    simpa [Reel.feed] using a

theorem push_start (w v : Word) :
    State (feed (install w) w.length v) (w++v) := by
  rw [←encoded]
  exact (starts w).feed v

end Rule30.ForwardLoom.Reel
