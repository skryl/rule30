import Rule30.CompassBellApertureSevenSoundCensusFilter
import Rule30.CompassBellApertureSevenSoundCensusStrike

/-! All command opportunities up to the common horizon have
calibrated empty-tape cells. The two false-selector arrivals are
set low simultaneously, using one rate per data length. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open Rotor.Front.Pair.Compass.Queue
open Flare
open ForwardLoom.Lens (stretch factor)
open SparseTag (Bits)

def ref (n : Nat) :=
  ForwardLoom.Spark.ref (Focus.Path.seed program) ForwardLoom.Spark.empty (index n+1)
def panel (n : Nat) := stretch (ref n) 433 0
def dial (n : Nat) := ForwardLoom.Dial.compile (panel n) (site n) (notes n)
def master (n : Nat) := Bank.master (ref n) (dial n) 0
def gain (n : Nat) := Bank.gain (dial n)
def period (n : Nat) := (ref n).P*gain n
def scale (n : Nat) := 13*((ref n).P*factor (dial n))
def radius : Int := ↑(Fast.raw program).length+2

def basis (n : Nat) : Shell.Choice where
  ref := ref n
  k := site n
  order := Focus.orderOf (Fast.raw program)
  power := Focus.power (Fast.raw program)

theorem pace (n : Nat) : period n=533*scale n := by
  rw [period,scale,gain,Bank.gain,Frame.factorEq,Nat.mul_left_comm _ 6929]
  omega

theorem rate (n : Nat) : (master n).P=period n := Bank.rate (ref n) (dial n) 0

theorem positive (n : Nat) : 0<period n := by
  rw [←rate];exact (master n).positive

theorem equipped (n : Nat) : (ref n).Loaded program :=
  ForwardLoom.Spark.header (Focus.literal program) _ _

private theorem spaceAux (q : Fast.Clock) (r : Int) (h : Focus.origin q r) (u : Nat) :
    Focus.origin (ForwardLoom.Spark.reset q u) r :=
  ⟨h.1,fun i l => Focus.blank q r h (q.P*u) i l⟩

theorem space (n : Nat) : Focus.origin (ref n) radius :=
  spaceAux (Focus.rawOrigin (Fast.raw program)) _ (Focus.room _)
    (ForwardLoom.Spark.shift (Focus.Path.seed program) ForwardLoom.Spark.empty (index n+1))

theorem installed (n i : Nat) (l : i≤index n) :
    ForwardLoom.Spark.Ready ForwardLoom.Spark.empty (master n) i := by
  have g : ForwardLoom.Spark.Ready ForwardLoom.Spark.empty (ref n) i :=
    ForwardLoom.Spark.fitted _ _ (by omega)
  exact (g.stretch 433 0).stretch (dial n) 0

theorem atEnd (n : Nat) : (master n).row (target n) ((master n).tap (site n))=true := by
  have g := installed n _ (Nat.le_refl _) []
  rw [vacant] at g
  exact g

theorem atMiss (n : Nat) (r : Bool) :
    (master n).row (missDate n r) ((master n).tap (site n))=false := by
  change (stretch (panel n) (dial n) 0).row _
    ((stretch (panel n) (dial n) 0).tap _)=false
  rw [ForwardLoom.Lens.tap,ForwardLoom.Lens.row]
  exact ForwardLoom.Dial.sound (panel n) (site n) (clear n) (note n r)
    (by cases r <;> simp [notes])

def signal (v : Bits) (b : Bool) :=
  (master v.length).row (entry v b+wait v) ((master v.length).tap (site v.length))

theorem matched (v : Bits) : signal v (parity v)=true := by
  rw [signal,appointed,atEnd]

theorem mismatched (v : Bits) : signal v (!parity v)=false := by
  rw [signal,arrival,atMiss]

theorem select (v : Bits) (b : Bool) : signal v b=true ↔ b=parity v := by
  by_cases h : b=parity v
  · rw [h,matched];simp
  rw [Bool.eq_not_of_ne h,mismatched];simp

theorem qualify (v : Bits) (b : Bool) :
    (signal v b && (filter v.length).eval (input v))=true ↔ Power (number v b) := by
  rw [Bool.and_eq_true,select,predicate,←decomposed]

end Rule30.Watched.Control.Seven.Edge.Sound.Census
