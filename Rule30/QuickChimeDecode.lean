import Rule30.QuickChimePhase

/-! No restriction is placed on any sample in a gap between certified
waves. Even a candidate starting at tick zero must pass all 277 tests. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
open Rule30.HiddenTile.Oak (wave)
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

variable {r : Nat → Row} {t a k : Nat} {b : Nat → Bool}

theorem outside {c : Bool} (g : sectionAt r a c)
    (f : hear r t) (l : t<a) (h : a≤t+27506) : False := by
  have v := before g f (by omega) (by omega)
  let i := (a-t)/101
  have m : i<272 := by unfold i;omega
  have e : t+rowTap i=a+shift i := by unfold rowTap i;omega
  have y := f.2.2.2.2.2 i m
  dsimp only at y
  rw [e,sensor,g _ (by have := shifts i;omega)] at y
  exact opposite i c y

theorem first (g : Signals r b) (f : hear r t) :
    ∃k,t=anchor k+48 ∧ b k=true := by
  have w : anchor 0≤t := Nat.le_of_not_gt fun l =>
    outside (g 0) f l (by unfold anchor;omega)
  let k := (t-9184)/period
  have h : anchor k≤t ∧ t<anchor (k+1) := by unfold anchor k period at *;omega
  by_cases l : t≤anchor k+61000
  · exact ⟨k,early (g k) f h.1 l⟩

  have q := g (k+1)
  have s : anchor (k+1)=anchor k+149221 := by unfold anchor period;omega
  by_cases u : t≤anchor k+121714
  · rw [s] at q
    exact False.elim (center (g k) q f (by omega) u)
  exact False.elim (outside q f h.2 (by omega))

theorem test (g : Signals r b) : hear r t ↔
    ∃k,t=anchor k+48 ∧ b k=true ∧ b (k+1)=true := by
  have step (k : Nat) : anchor k+48+149217=anchor (k+1)+44 := by unfold anchor period;omega
  constructor
  · intro f
    obtain ⟨k,rfl,e⟩ := first g f
    refine ⟨k,rfl,e,?_⟩
    have p := f.2.1
    dsimp only at p
    rw [step,sensor,g _ _ (by decide)] at p
    cases z : b (k+1)
    · rw [z] at p
      exact False.elim ((by decide : wave false 44≠false) p)
    rfl
  rintro ⟨k,rfl,l,u⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · dsimp only
    rw [Nat.add_zero,sensor,g _ 48 (by decide),l]
    decide
  · dsimp only
    rw [step,sensor,g _ _ (by decide),u]
    decide
  · dsimp only
    rw [Nat.add_assoc,supports (g k) _ (by decide) (by decide)]
    decide

  · dsimp only
    rw [Nat.add_assoc,supports (g k) _ (by decide) (by decide)]
    decide
  · dsimp only
    rw [Nat.add_assoc,supports (g k) _ (by decide) (by decide)]
    decide
  intro i hi
  have v := extent i hi
  dsimp only
  rw [Nat.add_assoc,supports (g k) _ (by omega) (by omega),needed]

theorem heard (g : Signals r b) : report r t ↔
    ∃k,t=anchor (k+1)+44 ∧ b k=true ∧ b (k+1)=true := by
  simp only [report,test g]
  constructor
  · rintro ⟨u,⟨k,rfl,p,q⟩,rfl⟩
    exact ⟨k,by unfold anchor period;omega,p,q⟩
  rintro ⟨k,rfl,p,q⟩
  exact ⟨_,⟨k,rfl,p,q⟩,by unfold anchor period;omega⟩

theorem accelerated (g : Signals r b) : report r t ↔
    ∃u,signal r u ∧ t+31291=u+period+31290 := by
  simp only [heard g,g.pair]
  constructor
  · rintro ⟨k,rfl,p,q⟩
    exact ⟨_,⟨k,rfl,p,q⟩,by unfold anchor period;omega⟩
  rintro ⟨u,⟨k,rfl,p,q⟩,h⟩
  exact ⟨k,by unfold anchor period at *;omega,p,q⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
