import Rule30.ForwardCarryCount

/-!
A fixed strictly increasing observation schedule on an ordinary row.
Each stage reports the change of one member of the second pair.
Higher stages are examined at later dates on that same row.
-/
namespace Rule30.ForwardCarry
open RingScan ForwardReach
open ForwardWall (Through rays actual)

def date (i : Nat) := period (i+4)

def inspect (x : Row) (y : Bool) (i : Nat) :=
  let g := station y i
  (g.output (rays x (date i+g.write))).right ^^
    (g.output (rays x (date i+g.use))).right

def firstHit (x : Row) (y : Bool) (i : Nat) :=
  (∀ j<i, inspect x y j=false) ∧ inspect x y i=true

theorem room (y : Bool) (i : Nat) : (station y i).d+4≤(station y (i+4)).d := by
  have a := increases y i
  have b := increases y (i+1)
  have c := increases y (i+2)
  have d := increases y (i+3)
  unfold Gate.site at *
  change (station y (i+1)).d+1≤(station y (i+2)).d at b
  change (station y (i+2)).d+1≤(station y (i+3)).d at c
  change (station y (i+3)).d+1≤(station y (i+4)).d at d
  omega

theorem dates (y : Bool) (i : Nat) :
    let g := station y i
    date i+g.load<date i+g.write ∧ date i+g.write<date i+g.use ∧
    date i+g.use<date (i+1) := by
  obtain ⟨a,b,_⟩ := (station y i).order
  have h := (location y i).2.2
  unfold date
  rw [show i+1+4=i+4+1 by omega,double (i+4)]
  have u : period i≤period (i+4) :=
    Nat.pow_le_pow_right (by decide) (show exponent i≤exponent (i+4) by unfold exponent;omega)
  dsimp only
  omega

theorem delay (y : Bool) (i c : Nat) :
    Through (steps (count y c) (date i)) (count y c) ((station y i).d+4) := by
  rw [count,rowAt,←steps_add,date]
  exact (antiperiod _ (i+4) _).before.short (room y i)

theorem observed (y : Bool) (i c : Nat) :
    inspect (row (count y c)) y i=report (count y c) (station y i) := by
  unfold inspect report
  simp only [actual]
  rw [steps_add,steps_add]
  unfold Gate.output Gate.read
  rw [cells_same ((delay y i c).time _),cells_same ((delay y i c).time _)]

theorem available (y : Bool) (i c : Nat) :
    Launch (steps (count y c) (date i)) (station y i) y true ↔ 2^i∣c := by
  have a := (delay y i c).short (show (station y i).d≤(station y i).d+4 by omega)
  rw [←ready_iff y i c]
  exact ⟨fun h => h.copy (fun j l => (a j l).symm),fun h => h.copy a⟩

theorem armed_until (y : Bool) (i c : Nat) :
    (∀ j<i, inspect (row (count y c)) y j=false) ↔
      Launch (steps (count y c) (date i)) (station y i) y true := by
  simp only [observed]
  rw [available,silent]

theorem first_iff (y : Bool) (i c : Nat) :
    firstHit (row (count y c)) y i ↔ 2^i∣c ∧ ¬2^(i+1)∣c := by
  simp only [firstHit,observed]
  exact first_report _ _ _

theorem exact (y : Bool) (c : Nat) :
    (∃ i,inspect (row (count y c)) y i=true) ↔ 0<c := by
  simp only [observed]
  exact finite_report _ _

theorem unbounded (y : Bool) (i : Nat) : firstHit (row (count y (2^i))) y i := by
  rw [first_iff]
  refine ⟨Nat.dvd_refl _,?_⟩
  have b : ¬2^(i+1)∣2^i*1 := by rw [divisible_more];decide
  simpa using b

end Rule30.ForwardCarry
