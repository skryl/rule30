import Rule30.ForwardLoomBobbinRingLocal

/-! Follow one actual high writer through one complete binary sweep.
There is an exact decomposition before and after the write, and
again when the previous generation has been consumed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word line table tick)

def Route (x : Word) (s t m : Nat) :=
  ∃v u z : Word, line source x s=true::(v++u) ∧
    line source x (s+1)=v++u++birth (phase s) ∧
    t=s+1+v.length ∧ line source x t=u++(birth (phase s)++z) ∧
    u.length=m

variable {x w : Word} {s t m k : Nat}

theorem launch {v u : Word} (h : line source x s=true::(v++u))
    (f : t=s+1+v.length) (g : u.length=m) : Route x s t m := by
  have a : line source x (s+1)=v++u++birth (phase s) := by
    rw [tick,h,show table source s=birth (phase s) from rfl]
    rfl
  have b := a
  rw [List.append_assoc] at b
  have d := sweep b
  rw [←f,List.append_assoc] at d
  exact ⟨v,u,_,h,a,f,d,g⟩

theorem mark {b : Bool} (h : w[k]?=some b) :
    w=w.take k ++ b::w.drop (k+1) ∧ (w.take k).length=k ∧
    k+1+(w.drop (k+1)).length=w.length := by
  obtain ⟨e,f⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨?_,List.length_take_of_le (Nat.le_of_lt e),by rw [List.length_drop];omega⟩
  have g := List.take_append_drop k w
  rw [List.drop_eq_getElem_cons e,f] at g
  exact g.symm

theorem sendAt (h : line source x s=w) (a : w[k]?=some true)
    (b : tally (phase s) (w.take k)=m) :
    Route x (s+k) (s+w.length) m := by
  obtain ⟨f,g,p⟩ := mark a
  have c := sweep (h.trans f)
  rw [g,List.cons_append] at c
  exact launch c (by omega) b

theorem Route.read (h : Route x s t m) {d : Nat} {b : Bool}
    (e : (birth (phase s))[d]?=some b) :
    field x (t+(m+d))=some b := by
  obtain ⟨v,u,z,_,_,_,a,f⟩ := h
  obtain ⟨g,_⟩ := List.getElem?_eq_some_iff.mp e
  have p : m+d<(u++(birth (phase s)++z)).length := by
    rw [List.length_append,List.length_append];omega
  rw [peek a _ p,List.getElem?_append_right (by omega),f,
    Nat.add_sub_cancel_left,List.getElem?_append_left g,e]

theorem reply {i : Index} {l r : Bank} {c : Pair}
    (h : Visible x (l++c::r) i s) :
    Route x (s+(work l+writer i)) (s+(work (l++c::r)+cost i))
      (work l+cursor i c) ∧ phase (s+(work l+writer i))=kind i := by
  obtain ⟨_,e,f⟩ := locate i l r c
  rw [←h.atPhase] at f
  have a := sendAt h.atWord e f
  rw [pageSize] at a
  rw [phases h.atPhase]
  exact ⟨a,(dates i).2.2.2.1⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
