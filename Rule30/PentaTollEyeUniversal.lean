import Rule30.PentaTollEyeCondition

/-! All interpreters have the same western program and initial
packet. This is an ordinary Rule 30 reduction conditional on a
physical return at one eastern site. The existence of appropriate
initial eastern tails is open. -/
namespace Rule30.Penta.Toll.Eye
open Station (machine template cable lifted)
open Rule30.HiddenTile.Holly.Home (period)
open DoubleRelay.Bobbin
set_option Elab.async false

def installedWest := template.western
def accepts (x : Row) := ∀i : Int,i<8 → x i=installedWest i

variable (p : Two.CM.Table) (σ : Two.CM.State) (x : Row)

theorem common : (machine p σ).western=installedWest := (machine p σ).sameWest template.s

def returnBy (l : Station.Line) (v : Nat → Bool) (x : Row) :=
  ∀j : Nat,0<j → run x (period*(l.D*j)-344) 220=
    (v j || (decide (l.N≤j) && run x (period*(j-l.N)+8) (-1)))

def Return := returnBy cable (lifted p σ) x

theorem returnBy_iff {Q : Type} (u : Station.Driver Q) :
    returnBy u.shared u.preload x ↔ u.Routes x := Iff.rfl

theorem route (g : Return p σ x) : (machine p σ).Routes x := by
  apply (returnBy_iff x (machine p σ)).mp
  rw [Station.constant]
  exact g

theorem initial (h : accepts x) : (machine p σ).fits x := by
  intro i l
  rw [common]
  exact h i l

theorem conditional (h : accepts x) (g : Return p σ x) :
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    ((∃t,plate.fires (run x t)) ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run x) t) ↔ Two.CM.Terminates p σ) := by
  have f := initial p σ x h
  have r := route p σ x g
  exact ⟨fun t => ((machine p σ).every f t).1,
    ((machine p σ).existsAlarm f r).trans (Pitch.universal p σ),
    ((machine p σ).eyeLate f r).trans (Pitch.universal p σ)⟩

end Rule30.Penta.Toll.Eye
