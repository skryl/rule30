import Rule30.DoubleRelayBobbinTrackPulseSlotSource

/-! A query at an unknown record. For every prefix and suffix there
is a single exact send date or no send anywhere in spacetime at that
detector. Only the input contains the position of the query. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot.Source
set_option Elab.async false

def job (u : Word) (a : Bool) (v : Word) := input (select u a v)
def line (u : Word) (a : Bool) (v : Word) := encoding.row (job u a v)

theorem edits (u : Word) (a : Bool) (v : Word) (f : Edits) (t : Nat) :
    detector.fires (trace (stock (select u a v)) (line u a v) f t) ↔
      t=500*u.length+496 ∧ (f u.length).getD a=true := by
  rw [line,job,literal,fired (installed _) f]
  constructor
  · rintro ⟨i,⟨b,c⟩,e,l,s,r⟩
    change c=true at r
    subst c
    obtain ⟨rfl,rfl⟩ := (unique u a v i b).mp e
    exact ⟨l,s⟩
  rintro ⟨e,l⟩
  exact ⟨u.length,(a,true),(unique u a v _ _).mpr ⟨rfl,rfl⟩,e,l,rfl⟩

theorem allTicks (u : Word) (a : Bool) (v : Word) (t : Nat) :
    detector.fires (run (line u a v) t) ↔
      t=500*u.length+496 ∧ Halts CTS.next CTS.halted (initial (job u a v)) := by
  have z := edits u a v (fun _ => none) t
  rw [ordinary] at z
  exact z.trans (and_congr_right fun _ => (choice u v a).symm)

theorem observed (u : Word) (a : Bool) (v : Word) (s : Nat) :
    wake (column (run (line u a v))) s ↔
      s=500*u.length+480 ∧ Halts CTS.next CTS.halted (initial (job u a v)) := by
  have g : (plan (stock (select u a v))).Installed (line u a v) := by
    rw [line,job,literal]
    exact installed _
  have e := same g (fun _ => none) s
  rw [ordinary,allTicks] at e
  rw [←e]
  exact and_congr_left fun _ => by omega

theorem correct (u : Word) (a : Bool) (v : Word) :
    Halts CTS.next CTS.halted (initial (job u a v)) ↔
      detector.eventually (encoding.row (job u a v)) := by
  constructor
  · intro h
    exact ⟨_,(allTicks u a v _).mpr ⟨rfl,h⟩⟩
  rintro ⟨t,h⟩
  exact ((allTicks u a v t).mp h).2

theorem silence (u : Word) (a : Bool) (v : Word) (h : a=false) (t : Nat) :
    ¬detector.fires (run (line u a v) t) := by
  intro z
  exact Bool.false_ne_true (h.symm.trans ((choice u v a).mp ((allTicks _ _ _ _).mp z).2))

theorem late (n : Nat) :
    ∃w : Word,n<w.length ∧ (∀t,t≤n → ¬detector.fires (run (encoding.row w) t)) ∧
      detector.eventually (encoding.row w) ∧ Halts CTS.next CTS.halted (initial w) := by
  let u := List.replicate n false
  have l : u.length=n := by simp [u]
  have g : ends (job u true []) := (choice u [] true).mpr rfl
  refine ⟨job u true [],?_,?_,(correct u true []).mp g,g⟩
  · rw [job,size,select,List.length_append,low,List.length_map,l]
    simp [low];omega
  intro t e z
  have h := ((allTicks u true [] t).mp z).1
  omega

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot.Source
