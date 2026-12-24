import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTreeProgram

/-! A terminal quiet panel aligns the same 3741-ray background at all depths.
The alignment depends only on the length of the installed region. -/
namespace Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
set_option Elab.async false

/-- Fix the residue modulo 29, then the remaining quotient modulo 129.
    Adding 29 uses restores the pad count and increases width by 29 times 481. -/
def rootPad (g : Nat) := (24+22*g)%29
def extra (g : Nat) := (129-(70*((g+width (rootPad g))/29))%129)%129
def alignWest (g : Nat) := rootPad g+29*extra g

theorem baseCycle (g : Nat) : (g+width (rootPad g))%29=0 := by
  unfold width
  rw [padCount]
  unfold rootPad
  omega

theorem westCycle (g : Nat) : (g+width (alignWest g))%3741=0 ∧ alignWest g<3741 := by
  have a := baseCycle g
  have e : width (alignWest g)=width (rootPad g)+29*481*extra g := by
    have h : compensate (alignWest g)=compensate (rootPad g) := by
      rw [padCount,padCount,alignWest]
      omega
    unfold width
    rw [h,alignWest]
    omega
  have t : rootPad g<29 := Nat.mod_lt _ (by decide)
  rw [e]
  unfold alignWest extra at *
  omega

def gap (d : Nat) := boot (align d)+(span d).rays-offset d
def wall (d : Nat) := alignWest (gap d)

open Token

def fill {d : Nat} (p : Tree d) := load p ++ [panel (wall d) false false]

theorem fixed {d : Nat} (p : Tree d) :
    move d≤rays (fill p) ∧ (rays (fill p)-move d)%3741=0 := by
  rw [fill,raysAppend,load,rays,rays,rays,length,length,(sizeOfProgram p).1,move]
  have e := (cycleWidth (align d)).1
  rw [quietCost] at e
  have k := room p
  have z : (gap d+width (wall d))%3741=0 := (westCycle _).1
  unfold gap at z
  omega

theorem place {d : Nat} (p : Tree d) :
    ∃u v,fill p=u++literal (result p)::v ∧
      rays u+1025=move d+date p ∧ 1025+29*periods u=date p := by
  obtain ⟨u,v,h,e⟩ := located p
  exact ⟨u,v++[panel (wall d) false false],by
    simp only [fill,h,List.append_assoc,List.cons_append],e⟩

end Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
