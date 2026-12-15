import Rule30.CompassBellApertureSevenSoundHarmony

/-! The horizon calibrates the actual empty-tape tap of every
command through every bracket. All the negative candidates are
then rejected by one extra speed choice for the same clock. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open Flare
open ForwardLoom.Lens (stretch factor)
open SparseTag (Bits)

def horizon (n : Nat) := index n (maxBracket n)
def ref (n : Nat) :=
  ForwardLoom.Spark.ref (Focus.Path.seed program) ForwardLoom.Spark.empty (horizon n+1)
def panel (n : Nat) := stretch (ref n) 433 0
def dial (n : Nat) := knob (panel n) n
def master (n : Nat) := Bank.master (ref n) (dial n) 0
def gain (n : Nat) := Bank.gain (dial n)
def period (n : Nat) := (ref n).P*gain n
def scale (n : Nat) := 13*((ref n).P*factor (dial n))
def radius : Int := ↑(Fast.raw program).length+2

def basis (n d : Nat) : Shell.Choice where
  ref := ref n
  k := site n d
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
    (ForwardLoom.Spark.shift (Focus.Path.seed program) ForwardLoom.Spark.empty (horizon n+1))

theorem upper {n d : Nat} (l : d≤maxBracket n) : index n d≤horizon n := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ l)
  unfold horizon index commands;omega

theorem atMost (w : Bits) : trial w≤horizon w.length := upper (bounded w)

theorem installed (n i : Nat) (l : i≤horizon n) :
    ForwardLoom.Spark.Ready ForwardLoom.Spark.empty (master n) i := by
  have g : ForwardLoom.Spark.Ready ForwardLoom.Spark.empty (ref n) i :=
    ForwardLoom.Spark.fitted _ _ (by omega)
  exact (g.stretch 433 0).stretch (dial n) 0

theorem high (n d : Nat) (l : d≤maxBracket n) :
    (master n).row (date n d (top d)) ((master n).tap (site n d))=true := by
  have g := installed n _ (upper l) []
  rw [vacant] at g
  rw [finalDate]
  exact g

theorem miss (n d k : Nat) (l : d≤maxBracket n) (a : 2^d<k) (b : k<top d) :
    (master n).row (date n d k) ((master n).tap (site n d))=false := by
  change (stretch (panel n) (dial n) 0).row _
    ((stretch (panel n) (dial n) 0).tap _)=false
  rw [ForwardLoom.Lens.tap,ForwardLoom.Lens.row,dial]
  exact low (panel n) n d k l a b

def signal (w : Bits) :=
  (master w.length).row (entry w+age w) ((master w.length).tap (site w.length (bracket w)))

theorem calibrated (w : Bits) : signal w=true ↔ Power (number w) := by
  rw [signal,arrival,choose]
  rcases Nat.lt_or_eq_of_le (brackets w).2 with h|h
  · rw [miss _ _ _ (bounded w) (brackets w).1 h]
    exact iff_of_false (by decide) (Nat.ne_of_lt h)
  rw [h,high _ _ (bounded w)];simp

end Rule30.Watched.Control.Seven.Edge.Sound.Population
