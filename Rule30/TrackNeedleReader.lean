import Rule30.TrackNeedleStep

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

variable {P : CTS.Program}

inductive Report (p : Nat → Int) : Nat → State P → Nat → Prop where
  | now {s : Nat} {q : State P} (e : q.stop=true) : Report p s q s
  | next {s t n : Nat} {q r : State P} (m : Move p s q t r) (g : Report p t r n) :
      Report p s q n

theorem Report.later {p : Nat → Int} {q : State P} {s t : Nat} (g : Report p s q t) : s≤t := by
  induction g with
  | now => exact Nat.le_refl _
  | next m _ ih => exact Nat.le_trans (Nat.le_of_lt m.progress) ih

theorem Report.unique {p : Nat → Int} {q : State P} {s t n : Nat}
    (a : Report p s q t) (b : Report p s q n) : t=n := by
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
theorem sound (a : Report (reading u) s q t) (g : Valid u s q c) :
    Halts CTS.next CTS.halted c := by
  induction a generalizing c with
  | now e => exact ⟨0,g.2.1.mp e⟩
  | next m _ ih =>
    have l : ¬CTS.halted c := fun e => Bool.noConfusion (m.1.symm.trans (g.2.1.mpr e))
    obtain ⟨_,_,f,y⟩ := advance h g l
    obtain ⟨rfl,rfl⟩ := m.unique f
    obtain ⟨n,r⟩ := ih y
    exact ⟨n+1,r⟩

include h in
theorem complete (g : Valid u s q c) (l : Halts CTS.next CTS.halted c) :
    ∃t,Report (reading u) s q t := by
  obtain ⟨n,e⟩ := l
  induction n generalizing s q c with
  | zero => exact ⟨_,Report.now (g.2.1.mpr e)⟩
  | succ n ih =>
    by_cases f : CTS.halted c
    · exact ⟨_,Report.now (g.2.1.mpr f)⟩
    obtain ⟨_,_,m,y⟩ := advance h g f
    obtain ⟨_,b⟩ := ih y e
    exact ⟨_,Report.next m b⟩

def Reads (P : CTS.Program) (x : Row) (n : Nat) :=
  ∃p,Stream x p ∧ Report p 0 (Init P p) n

include h in
theorem interpreter (P : CTS.Program) :
    (∃n,Reads P (encode u) n) ↔ Halts CTS.next CTS.halted (CTS.initial P u) := by
  constructor
  · rintro ⟨n,p,s,a⟩
    rw [identifiable u s] at a
    exact sound h a (initial h P)
  intro l
  obtain ⟨n,a⟩ := complete h (initial h P) l
  exact ⟨n,_,installed u,a⟩

end Rule30.TrackNeedle
