import Rule30.ForwardLoomBobbinSealCheck

/-! If the output is short by a suffix, remove this suffix from the
input. The new suffix is exactly its descendants under the uniquely
reconstructed phases. A nonempty closed alphabet then contradicts
strict descent of the input length. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seal
open Action (act below)
open Clone (Node)
set_option Elab.async false

variable {a s w : Tape} {u v : Node}

theorem inside.join {x y : Tape} (h : inside a x=true) (e : inside a y=true) :
    inside a (x++y)=true := by
  simp only [inside,Bool.and_eq_true,bne_iff_ne,List.all_append] at *
  exact ⟨fun d => h.1 (List.append_eq_nil_iff.mp d).1,h.2,e.2⟩

theorem inside.more (c : wall s a=true) (h : inside a w=true) :
    act w s=s ∧ inside a (below w s)=true := by
  induction w with
  | nil => contradiction
  | cons r w ih =>
    simp only [inside,Bool.and_eq_true,List.all_cons,List.contains_iff_mem] at h
    have f := List.all_eq_true.mp c r h.2.1
    simp only [Clone.arc_eq,Bool.and_eq_true,beq_iff_eq] at f
    by_cases k : w=[]
    · rw [k];exact f
    obtain ⟨e,g⟩ := ih (by
      rw [inside,Bool.and_eq_true,bne_iff_ne]
      exact ⟨k,h.2.2⟩)
    rw [show r::w=[r]++w from rfl,Action.append,below.product,f.1,e]
    exact ⟨rfl,inside.join f.2 g⟩

theorem blocked.more (h : blocked u=true) : blocked (retreat u)=true := by
  rcases u with ⟨s,w⟩
  change (inside (shield s) w && wall s (shield s))=true at h
  rw [Bool.and_eq_true] at h
  obtain ⟨f,g⟩ := inside.more h.2 h.1
  have e := back_eq s w
  rw [f] at e
  change blocked (back s w)=true
  rw [e,blocked,Bool.and_eq_true]
  exact ⟨g,h.2⟩

theorem trim (e : act w s=u.1) (f : w=below w s++u.2) :
    act (below w s) s=(retreat u).1 ∧
    below w s=below (below w s) s++(retreat u).2 := by
  rw [f,Action.append] at e
  have b : retreat u=(act (below w s) s,below u.2 (act (below w s) s)) := by
    rw [retreat,←e,back_eq]
  rw [b]
  refine ⟨rfl,?_⟩
  have g := congrArg (fun t=>below t s) f
  exact g.trans (below.product _ _ _)

theorem blocked.impossible (h : blocked u=true) (e : act w s=u.1)
    (f : w=below w s++u.2) : False := by
  generalize d : w.length=n
  induction n using Nat.strongRecOn generalizing w u with
  | ind n ih =>
    have b := blocked.more h
    have j : u.2≠[] := by
      rw [blocked,Bool.and_eq_true] at h
      have a := h.1
      rw [inside,Bool.and_eq_true,bne_iff_ne] at a
      exact a.1
    have z := congrArg List.length f
    rw [List.length_append] at z
    have l : u.2.length≠0 := fun g => j (List.eq_nil_of_length_eq_zero g)
    obtain ⟨k,m⟩ := trim e f
    exact ih _ (show (below w s).length<n by omega) b k m rfl

theorem Bridge.lift (h : Bridge (retreat u) v) : Bridge u v := by
  intro s w e f
  obtain ⟨k,m⟩ := trim e f
  obtain ⟨x,d,g,j⟩ := h _ _ k m
  have z := congrArg List.length f
  rw [List.length_append] at z
  exact ⟨x,by omega,g,j⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Seal
