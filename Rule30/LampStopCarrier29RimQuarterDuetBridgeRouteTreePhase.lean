import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTree

/-! Place the terminal observer at fixed absolute sites with a common eastern period. -/
namespace Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
set_option Elab.async false

/-- Choose by depth alone. Each length is at most 53. -/
def pad : Fin 35 → Nat := fun i =>
  [34,40,46,52,3,0,6,12,18,24,30,36,42,48,45,51,2,8,
    5,11,17,23,29,35,41,47,53,4,1,7,13,19,16,22,28][i.val]!

theorem residues : ∀i : Fin 35,(drift (pad i)+i.val)%35=0 ∧ pad i≤53 := by
  decide +kernel

def align (d : Nat) := pad ⟨offset d%35,by omega⟩

def move (d : Nat) := drift (align d)+offset d

theorem phase (d : Nat) : move d%35=0 ∧ align d≤53 := by
  have h := residues ⟨offset d%35,by omega⟩
  change (drift (align d)+offset d%35)%35=0 ∧ align d≤53 at h
  rw [move,←Nat.add_mod_mod]
  exact h

def date {d : Nat} (p : Tree d) := 1025+boot (align d)+wait p

theorem earlier {d : Nat} (p q : Tree d) :
    date p<date q ↔ index p<index q := by
  simpa [date] using dateOrder p q

theorem exactDate {d : Nat} (p q : Tree d) :
    date p=date q ↔ index p=index q := by
  have h := earlier p q
  have u := earlier q p
  omega

end Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
