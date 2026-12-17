import Rule30.PentaTollSwiftWakeBellGate

/-!
Classify both ordinary continuations and the separate one-cell
comparisons. Route zero is silence. The other two launch positions
are 8 and 16. Once triggered, every subsequent doubling has the
exact period and stationary consequences proved above.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
open Carrier (ray Agree)
open ZeroReturn.GrowingGate (ether patch)
set_option Elab.async false
set_option maxHeartbeats 1900000

def route (a b f : Bool) : Nat :=
  if gate a b ^^ f then if a || b || f then 16 else 0 else 8

def Routed (x : Row) (j : Nat) :=
  if j=0 then x=ether else ∃ s,s≤10 ∧ Launch x j s

theorem delayed : Launch (stage false true true) 16 10 := by
  have west : Agree 0 reroute ether := fun i r => (low false true true).1 i (by omega)
  change Launch reroute 16 10
  refine ⟨west,by decide,by decide,?_,?_⟩
  · intro i l
    by_cases z : i≤0
    · rw [west.after 10 i z,rest (show 10%5=0 by decide)]
    rw [twentyGate i (by omega) (by omega),if_neg (by omega)]
  rw [twentyGate _ (by decide) (by decide),if_pos (by decide)]

theorem classified (a b f : Bool) : Routed (stage a b f) (route a b f) := by
  cases a <;> cases b <;> cases f
  · exact quiet
  · exact ⟨0,by decide,fast (by decide)⟩
  · exact ⟨0,by decide,fast (by decide)⟩
  · exact ⟨10,by decide,delayed⟩
  · exact ⟨10,by decide,slow false⟩
  · exact ⟨0,by decide,fast (by decide)⟩
  · exact ⟨10,by decide,slow true⟩
  exact ⟨0,by decide,fast (by decide)⟩

theorem silent (i : Int) (t : Nat) : ¬alarm (run ether t) i :=
  calm (b:=i+↑t) (fun _ _ => rfl) (by omega)

theorem changedRoute (a b : Bool) :
    route a b true≠route a b false := by cases a <;> cases b <;> decide

theorem existence (a b : Bool) : route a b false≠0 ↔ (a || b)=true := by
  cases a <;> cases b <;> decide

theorem launches (a b f : Bool) (p : route a b f≠0) :
    ∃ s,s≤10 ∧ Launch (stage a b f) (route a b f) s := by
  have g := classified a b f
  rwa [Routed,if_neg p] at g

theorem running (a b f : Bool) (p : route a b f≠0) :
    ∃ s,s≤10 ∧ Dynamic (stage a b f) (clock (route a b f) s) := by
  obtain ⟨s,l,v⟩ := launches a b f p
  exact ⟨s,l,v.growth⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
