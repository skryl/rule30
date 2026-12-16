import Rule30.TrackStationStep

namespace Rule30.TrackStation
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)

variable {P : CTS.Program}

inductive Notice (p : Board) : Nat → State P → Nat → Prop where
  | now {s : Nat} {q : State P} (e : q.stop=true) : Notice p s q s
  | next {s t n : Nat} {q r : State P} (m : Cycle p s q t r) (g : Notice p t r n) :
      Notice p s q n

theorem Notice.unique {p : Board} {q : State P} {s t n : Nat}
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
theorem verified (a : Notice (place u) s q t) (g : Aligned u s q c) :
    Halts CTS.next CTS.halted c := by
  induction a generalizing c with
  | now e => exact ⟨0,g.2.1.mp e⟩
  | next m _ ih =>
    have l : ¬CTS.halted c := fun e => Bool.noConfusion (m.1.symm.trans (g.2.1.mpr e))
    obtain ⟨_,_,f,y⟩ := step h g l
    obtain ⟨rfl,rfl⟩ := m.unique f
    obtain ⟨n,r⟩ := ih y
    exact ⟨n+1,r⟩

include h in
theorem total (g : Aligned u s q c) (l : Halts CTS.next CTS.halted c) :
    ∃t,Notice (place u) s q t := by
  obtain ⟨n,e⟩ := l
  induction n generalizing s q c with
  | zero => exact ⟨_,Notice.now (g.2.1.mpr e)⟩
  | succ n ih =>
    by_cases f : CTS.halted c
    · exact ⟨_,Notice.now (g.2.1.mpr f)⟩
    obtain ⟨_,_,m,y⟩ := step h g f
    obtain ⟨_,b⟩ := ih y e
    exact ⟨_,Notice.next m b⟩

def Reports (B : Board) (P : CTS.Program) (n : Nat) := Notice B 0 (start P) n

include h in
theorem iff_halts (P : CTS.Program) :
    (∃n,Reports (place u) P n) ↔ Halts CTS.next CTS.halted (CTS.initial P u) :=
  ⟨by rintro ⟨n,r⟩;exact verified h r (boot h P),total h (boot h P)⟩

end Rule30.TrackStation
