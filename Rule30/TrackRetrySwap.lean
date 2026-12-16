import Rule30.TrackRetry

/-! Keep both Retry installations and their exact starting tapes, but
ask how the same raw words fare under the Track table P = 1011. -/
namespace Rule30.TrackRetry

open ForwardLoom.Retry (Loaded Gate packet)
open ForwardLoom.Bobbin (vacant terminal live stride Live)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 8192

def sampleProgram := DoubleRelay.Bobbin.Track.Shape.table [true,false,true,true]
def remaining (i : ForwardLoom.Bobbin.Mode) (k : Nat) :=
  line sampleProgram (ForwardLoom.Bobbin.seed 0 i) k

theorem short : (remaining .w 230).length=67 := by decide +kernel
theorem long : (remaining .x 230).length=79 := by decide +kernel

theorem drains : remaining .w 408=[false] ∧ remaining .w 409=[] ∧
    remaining .x 516=[false] ∧ remaining .x 517=[] := by decide +kernel


variable {p : Gate} {x y : Row}

theorem missed (g : Loaded x 0 p .x) : remaining .x 517=[] ∧
    ∀k, ¬packet (run x (stride*k)) := by
  refine ⟨drains.2.2.2,?_⟩
  intro k
  rw [g.sends,vacant]
  exact (live (i:=.x) (.inl rfl) 0 k).ne

theorem premature (g : Loaded y 0 p .w) :
    (remaining .w (5*46)).length=67 ∧
    ∀k, packet (run y (stride*k)) ↔ 46≤k := by
  refine ⟨short,?_⟩
  intro k
  rw [g.sends,vacant,terminal]
  rfl

theorem installed (p : Gate) {n : Nat} (a : ForwardLoom.Retry.Loop p n) :
    ∃x y, Loaded x 0 p .x ∧ Loaded y 0 p .w ∧ (∀k, ¬packet (run x (stride*k))) ∧
      ∀k, packet (run y (stride*k)) ↔ 46≤k := by
  obtain ⟨e,h⟩ := a.common 0
  exact ⟨_,_,h .x,h .w,(missed (h .x)).2,(premature (h .w)).2⟩

end Rule30.TrackRetry
