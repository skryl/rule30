import Rule30.TagRelayVetoPins

/-! Terminate after any prescribed number of returns. The terminal
short and long words remain exact over the entire subsequent orbit.
The physical contacts agree on a common prefix cone. -/
namespace Rule30.TagRelay.Veto.Prefix
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home hiding date
open Rotor.Front.Pair.Compass.Siren (after)
open Head (triple)
open QueueVeto (trial)
open Pins (face date)
open Serial (finalDetector finalWord finalConfirmed)
open Rotor.Front.Pair.Compass (bit)

def card (p : Radix.Control) : Stock.Card := .custom
  ⟨p.next,Radix.Station.last p,fun {_ y i} h =>
    Radix.Station.Round.returns (p:=p) (i:=i) (y:=y) h,fun {_ y _ i j _} h g l e =>
    Radix.Station.Round.equal (o:=p) (i:=i) (j:=j) (y:=y) h g (Nat.le_of_lt l) e⟩

def script (r s : Nat) : Stock.Script := fun k => card (program r s k)
def board (r s n : Nat) (a b : Bool) := face (Stock.tape (script r s) n 0) a b
def Ready (x : Row) (r s n : Nat) (a b : Bool) :=
  Stock.Ready (run x 78) (script r s) n 0 (triple a b true)

def hit (r s n : Nat) (a b : Bool) (t : Nat) :=
  ∃k,k≤n ∧ t=date k ∧ trial r s<k ∧ alert a b=true

variable {x : Row} {r s n k t : Nat} {a b : Bool}

theorem installed (r s n : Nat) (a b : Bool) : Ready (board r s n a b) r s n a b :=
  Pins.restored _ _ _

theorem labels (r s : Nat) (a b : Bool) (k : Nat) :
    Stock.value (script r s) (triple a b true) k=reg r s a b k := stateAt _ _ _ _ _

theorem Ready.read (h : Ready x r s n a b) (l : k<n) :
    run x (78+(period*k+66987)) 1184=head (after (beginAt r s a b) k) := by
  have q := (Stock.Ready.atTurn h (Nat.le_of_lt l)).round l
  rw [labels] at q
  rw [run_add,run_add,←(trace _ _ _ _ _).1]
  exact (gate r s k).pin (y:=Stock.tape (script r s) n (k+1)) q

theorem Ready.early (h : Ready x r s n a b) (l : t<78) : ¬found x t := by
  apply Pins.early (i:=triple a b true) _ _ l
  · intro u v
    have z := (Stock.Ready.history h).hears (Nat.zero_le n) u (Or.inl v)
    rw [←run_add,←Nat.add_assoc,show 78+anchor 0=1043 by decide] at z
    exact z
  have z := Stock.Ready.blank h (Nat.zero_le _)
  rw [←run_add] at z
  exact z

theorem Ready.vertical (h : Ready x r s n a b) (t : Nat) :
    found x t ↔ hit r s n a b t := by
  by_cases u : t<78
  · refine iff_of_false (h.early u) ?_
    rintro ⟨_,_,rfl,_⟩;unfold date at u;omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
  have e : found x (78+d) ↔ Permit.heard (run (run x 78)) d := by
    simp only [found,Permit.heard,Nat.add_assoc,run_add]
  simp only [e,(Stock.Ready.history h).vertical,Stock.marked,labels,flagged,hit,date,Nat.add_left_cancel_iff]

theorem Ready.spatial (h : Ready x r s n a b) (t : Nat) :
    detector.fires (run x t) ↔ hit r s n a b t := by
  refine ⟨fun f => (h.vertical t).mp (confirmed f),?_⟩
  rintro ⟨j,l,rfl,u,v⟩
  rw [date,run_add,Stock.Ready.spatial h]
  exact ⟨j,l,rfl,(labels _ _ _ _ _).trans ((flagged _ _ _ _ _).mpr ⟨u,v⟩)⟩

theorem Ready.release (h : Ready x r s n a b) (l : done r s≤n) (t : Nat) :
    finalDetector.fires (run x t) ↔ t=date n ∧ Halts CTS.next QueueVeto.p.marked (beginAt r s a b) := by
  by_cases u : t<78
  · refine iff_of_false (fun f => h.early u (fun k b => finalConfirmed f k (by omega))) ?_
    rintro ⟨rfl,_⟩;unfold date at u;omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
  rw [run_add,Stock.Ready.finalSpatial h,labels,flagged,source_iff,date,Nat.add_left_cancel_iff,
    and_iff_right (show trial r s<n from l)]

theorem Ready.exterior (h : Ready x r s n a b) (k : Nat) :
    x (Serial.left (date n)-1-↑k)=bit (-↑k) := by
  apply Serial.outside
  intro j l
  rw [date,run_add]
  exact Stock.Ready.final h j l

end Rule30.TagRelay.Veto.Prefix
