import Rule30.CouplerNandTable

/-! A positive wire at station+29 with no eastern condition. The low
branch uses the next two cells and admits arbitrary bits beyond them. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Nand

def Wire (x : Row) (d : Int) :=
  Lower x d 4 ∧ Has x (d+1) 28 0x018b50c7 ∧
    (x (d+29)=false → x (d+30)=true ∧ x (d+31)=false)

variable {x y : Row} {d : Int}

theorem Wire.free (g : Wire x d) (e : ∀ i<d+29, y i=x i) (h : y (d+29)=true) :
    Wire y d := by
  refine ⟨?_,?_,by simp [h]⟩
  · intro i
    rw [e _ (by omega),g.1]
  intro i l
  rw [e _ (by omega),g.2.1 _ l]

private theorem cell (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i l
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

theorem Wire.fire (g : Wire x d) (e : x (d+29)=true) :
    trace x d 4 72 ∧ Pulse (run x 72) d := by
  have s := (g.2.1.append (cell x _)).append (cell x _)
  rw [show d+1+↑(28:Nat)=d+29 by omega,show d+1+↑(28+1:Nat)=d+30 by omega,e] at s
  have r : rise.holds x d := by
    cases h : x (d+30) <;> rw [h] at s
    · exact ⟨17,by decide,s⟩
    exact ⟨49,by decide,s⟩
  have y := verified g.1 r riseOK
  rw [show risePath.length=72 by decide] at y
  exact ⟨y.1,y.1.2.phase (by decide),y.2⟩

theorem Wire.silent (g : Wire x d) (e : x (d+29)=false) :
    Off x d ∧ Locked (run x 42) d 46 := by
  have s := (((g.2.1.append (cell x _)).append (cell x _)).append (cell x _)).append (cell x _)
  obtain ⟨a,b⟩ := g.2.2 e
  rw [show d+1+↑(28:Nat)=d+29 by omega,show d+1+↑(28+1:Nat)=d+30 by omega,
      show d+1+↑(28+1+1:Nat)=d+31 by omega,show d+1+↑(28+1+1+1:Nat)=d+32 by omega,
      e,a,b] at s
  have r : flat.holds x d := by
    cases h : x (d+32) <;> rw [h] at s
    · exact ⟨8,by decide,s⟩
    exact ⟨40,by decide,s⟩
  have y := closed g.1 r flatOK
  rw [show flatPath.length=42 by decide] at y
  exact y

theorem Wire.force (g : Wire x d) (e : ∀ i<d+29, y i=x i) (h : y (d+29)=true) (n : Nat) :
    First y (d-41*↑n) (72+129*n) ∧ Pulse (run y (72+129*n)) (d-41*↑n) := by
  have z := (g.free e h).fire h
  exact deliver z.1 z.2 n

end Nand
end Rule30.Coupler
