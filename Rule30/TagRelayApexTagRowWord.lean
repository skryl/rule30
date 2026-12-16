import Rule30.TagRelayApexTagRowSize
import Rule30.TagRelayApexSimulation
import Rule30.TagRelayApexTagShort

/-! Every step of the (ε, ε, 011) dictionary program has a fixed physical duration.
The same fifteen-site spatial detector, tested on every tick, witnesses halting. -/
namespace Rule30.TagRelay.Apex.Tag.RowWord
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
set_option Elab.async false

variable {x : Row} {i : Nibble}

theorem marked (g : Prepared x i) {n : Nat} (h : reaches i n=[]) :
    detector.fires (run x (visit*n+2107)) := by
  have z := ready g n
  rw [(empty i n).mpr h] at z
  rw [run_add]
  exact launch (r:=reader) (n:=distance spins)
    (y:=(step n).west (carry spins (Stream.tape program (n+1)))) z (far spins)

theorem alarm (g : Prepared x i) (t : Nat) :
    detector.fires (run x t) ↔ ∃n,t=visit*n+2107 ∧ reaches i n=[] := by
  constructor
  · intro a
    exact (Short.alarm g t).mp (forces a)
  rintro ⟨n,rfl,h⟩
  exact marked g h

theorem first (g : Prepared x i) (n : Nat) :
    (detector.fires (run x (visit*n+2107)) ∧
      ∀t,t<visit*n+2107 → ¬detector.fires (run x t)) ↔
    (reaches i n=[] ∧ ∀m,m<n → reaches i m≠[]) := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨j,e,h⟩ := (alarm g _).mp a
    have q : j=n := by unfold visit at e;omega
    subst j
    exact ⟨h,fun m l r => b _ (by unfold visit;omega) (marked g r)⟩
  rintro ⟨a,b⟩
  refine ⟨marked g a,?_⟩
  intro t l f
  obtain ⟨m,rfl,h⟩ := (alarm g t).mp f
  exact b m (by unfold visit at l;omega) h

theorem clocked : Clocked source detector visit 2107 tape Prepared :=
  ⟨by decide,fun h t => alarm h t⟩

def simulation : Simulation (@CTS.next source) CTS.halted detector := clocked.simulation

theorem starts (g : Prepared x i) :
    simulation.Rel (CTS.initial source (tape i)) x := clocked.starts g

theorem correct (g : Prepared x i) :
    Halts CTS.next CTS.halted (CTS.initial source (tape i)) ↔ detector.eventually x :=
  clocked.correct g

/-- The encoding and detector are uniform over the sixteen tapes. -/
theorem physical : ∃e : Encoding,∀i,
    simulation.Rel (CTS.initial source (tape i)) (e.row (tape i)) ∧
    (∀t,detector.fires (run (e.row (tape i)) t) ↔ ∃n,t=visit*n+2107 ∧ reaches i n=[]) ∧
    (Halts CTS.next CTS.halted (CTS.initial source (tape i)) ↔
      detector.eventually (e.row (tape i))) := by
  obtain ⟨e,h⟩ := encoding
  exact ⟨e,fun i => ⟨starts (h i),alarm (h i),correct (h i)⟩⟩

end Rule30.TagRelay.Apex.Tag.RowWord
