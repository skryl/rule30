import Rule30.PentaTollSwiftInstruction

/-! A local Rule 30 simulation relation for the stationary receiver.
The relation uses its current eastern suffix. It does not refer to
the original word, the past orbit, or a future source trajectory. -/
namespace Rule30.Penta.Toll.Swift.Nine
open Triad (Token beginAt)
set_option Elab.async false
variable {Q : Type}

def simulation (c : Code (Token Q)) (u : Sender Q) :
    Simulation (Two.step u.p) (Two.stopped u.p) plate where
  Rel s x := ∃n d, Loaded c u s (scene x n) d ∧ ∀t,t<length*n → ¬plate.fires (run x t)
  finish := by
    rintro s x ⟨n,d,a,_⟩ stop
    obtain ⟨j,_,_,g⟩ := a.instruction
    obtain ⟨t,_,l⟩ := g.mp stop
    exact ⟨length*n+t,by rw [run_add];exact l⟩
  advance := by
    rintro s x ⟨n,d,a,b⟩ moving
    obtain ⟨j,f,h,g⟩ := a.instruction
    have p := a.1.channel.pos
    refine ⟨length*n+length*j,by unfold length;omega,⟨0,d+8*j,?_,?_⟩,?_⟩
    · rw [scene,Nat.mul_zero,run,run_add]
      exact h
    · intro t l
      omega
    intro t l hit
    by_cases v : t<length*n
    · exact b t v hit
    apply moving
    refine g.mpr ⟨t-length*n,by omega,?_⟩
    rw [scene,←run_add,Nat.add_sub_of_le (by omega)]
    exact hit

variable {c : Code (Token Q)} {u : Sender Q} {x : Row}

/-- The shifted launch is cold and silent for the entire prefix. -/
theorem Format.launch (a : Format c u) (e : Fits x u.program)
    (l : c.Line (beginAt u.s) (receive u.program x) (voice x)) :
    (simulation c u).Rel u.s x := by
  let n := c.period*(beginAt u.s).length
  refine ⟨n,c.period+8*n,a.start e l,?_⟩
  intro t f hit
  obtain ⟨i,g,b⟩ := (e.fires _).mp hit
  have low := l.blank (admittedHigh e) i (by unfold n length at *;omega)
  simp [mark,low] at b

/-- The actual source configuration after m instructions is
available from an unmodified later copy of the installation.
The frame width is a function of the elapsed slot count alone. -/
theorem Format.returns (a : Format c u) (e : Fits x u.program)
    (l : c.Line (beginAt u.s) (receive u.program x) (voice x)) (m : Nat) :
    ∃j,m+c.period*(beginAt u.s).length≤j ∧
      Loaded c u (iterateSource (Two.step u.p) u.s m) (scene x j) (c.period+8*j) := by
  let n := c.period*(beginAt u.s).length
  have b : Loaded c u u.s (scene x n) (c.period+8*n) := a.start e l
  obtain ⟨i,h,v⟩ := b.state m
  refine ⟨n+i,by unfold n;omega,?_⟩
  rw [scene,Nat.mul_add,run_add,show c.period+8*(n+i)=c.period+8*n+8*i by omega]
  exact v

end Rule30.Penta.Toll.Swift.Nine
