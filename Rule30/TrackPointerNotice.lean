import Rule30.TrackPointerStep

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

variable {P : CTS.Program}

inductive Notice (p : Nat → Int) : Nat → State P → Nat → Prop where
  | now {s : Nat} {q : State P} (e : q.stop=true) : Notice p s q s
  | next {s t n : Nat} {q r : State P} (m : Cycle p s q t r) (g : Notice p t r n) :
      Notice p s q n

theorem Notice.later {p : Nat → Int} {q : State P} {s t : Nat} (g : Notice p s q t) : s≤t := by
  induction g with
  | now => exact Nat.le_refl _
  | next m _ ih => exact Nat.le_trans (Nat.le_of_lt m.progress) ih

theorem Notice.unique {p : Nat → Int} {q : State P} {s t n : Nat}
    (a : Notice p s q t) (b : Notice p s q n) : t=n := by
  induction a generalizing n with
  | now e =>
    cases b with
    | now => rfl
    | next m _ => have := m.1;rw [e] at this;cases this
  | next m _ ih =>
    cases b with
    | now e => have := m.1;rw [e] at this;cases this
    | next l g =>
      obtain ⟨rfl,rfl⟩ := m.unique l
      exact ih g

variable {u : Word} (h : u≠[]) {s t : Nat} {q : State P} {c : CTS.Config P}

include h in
theorem verified (a : Notice (reading u) s q t) (g : Valid u s q c) :
    Halts CTS.next CTS.halted c := by
  induction a generalizing c with
  | now e => exact ⟨0,g.2.1.mp e⟩
  | next m _ ih =>
    have l : ¬CTS.halted c := fun e => Bool.noConfusion (m.1.symm.trans (g.2.1.mpr e))
    obtain ⟨_,_,f,y⟩ := cycle h g l
    obtain ⟨rfl,rfl⟩ := m.unique f
    obtain ⟨n,r⟩ := ih y
    exact ⟨n+1,r⟩

include h in
theorem total (g : Valid u s q c) (l : Halts CTS.next CTS.halted c) :
    ∃t,Notice (reading u) s q t := by
  obtain ⟨n,e⟩ := l
  induction n generalizing s q c with
  | zero => exact ⟨_,Notice.now (g.2.1.mpr e)⟩
  | succ n ih =>
    by_cases f : CTS.halted c
    · exact ⟨_,Notice.now (g.2.1.mpr f)⟩
    obtain ⟨_,_,m,y⟩ := cycle h g f
    obtain ⟨_,b⟩ := ih y e
    exact ⟨_,Notice.next m b⟩

end Rule30.TrackPointer
