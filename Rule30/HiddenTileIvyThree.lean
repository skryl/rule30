import Rule30.HiddenTileIvyClock

/-! Three temporal samples at site zero detect every occupied launch
of the XOR loop. The test has no clock phase or turn index input. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot older)
open Twig (rhythm rotate state input)

def three (r : Nat → Row) (t : Nat) :=
  r t 0=true ∧ r (t+period) 0≠r (t+2*period) 0

variable {x : Row} {i : Slot} {k u : Nat}

theorem Ready.compare (g : Ready x rhythm i) (k u : Nat) (l : u<period) :
    three (run x) (period*k+u) ↔
      run x (period*k+u) 0=true ∧
      differs (rotate (state rhythm 0 i k)) (rotate (rotate (state rhythm 0 i k))) u := by
  have c : Clock (run x) (state rhythm 0 i) := Ready.clock (m:=rotate) g
  have d := c (k+1) (k+2) u l
  rw [three,show period*k+u+period=period*(k+1)+u by unfold period;omega,
    show period*k+u+2*period=period*(k+2)+u by unfold period;omega,d]
  rfl


theorem Ready.waveAt {f : Twig.Feed} (g : Ready x f i) (k u : Nat) (l : u≤horizon) :
    run x (period*k+gate+u) 0=wave (state f 0 i k) u := by
  rw [←trace]
  exact Aligned.signals g k u l

theorem Ready.test (g : Ready x rhythm i) (k u : Nat) (l : u<period) :
    three (run x) (period*k+u) ↔ u=24483 ∧ occupied x k := by
  rw [g.compare k u l,g.read]
  by_cases a : u=24483
  · subst u
    rw [show period*k+24483=period*k+gate+31 by unfold gate;omega,g.waveAt k 31 (by decide)]
    generalize state rhythm 0 i k=z
    unfold differs
    decide +revert
  by_cases b : u=24517
  · subst u
    rw [show period*k+24517=period*k+gate+65 by unfold gate;omega,g.waveAt k 65 (by decide)]
    generalize state rhythm 0 i k=z
    unfold differs
    decide +revert
  have e : ∀z : Slot,(rotate z==0)=(rotate (rotate z)==0) := by decide +kernel
  simp [differs,a,b,e (state rhythm 0 i k)]

theorem Ready.three (g : Ready x rhythm i) (t : Nat) :
    Ivy.three (run x) t ↔ ∃k,t=194945*k+24483 ∧ occupied x k := by
  have e := g.test (t/period) (t%period) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at e
  refine e.trans ⟨fun h => ⟨_,by unfold period at *;omega,h.2⟩,?_⟩
  rintro ⟨k,p,a⟩
  rw [show t/period=k by unfold period;omega]
  exact ⟨by unfold period;omega,a⟩

theorem threeProgram :
    ∃e : Encoding,
      (∀w,Ready (e.row w) rhythm (input w)) ∧
      ∀w t,three (run (e.row w)) t ↔ ∃k,t=194945*k+24483 ∧ occupied (e.row w) k := by
  obtain ⟨e,g,_⟩ := forever
  exact ⟨e,g,fun w => (g w).three⟩

end Rule30.HiddenTile.Ivy
