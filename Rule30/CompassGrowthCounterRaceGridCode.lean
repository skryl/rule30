import Rule30.CompassGrowthCounterRaceGridFamily

/-!
A total input map. Split a binary word into two halves and
use their independent weights i and j. All words of the same
length share one finite physical interval. The stationary
comparison is set by arithmetic on the two amounts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Pulse (Word)
open Stop (detector)

def width (w : Word) := (w.length+1)/2
def fst (w : Word) := (w.take (width w)).count true
def snd (w : Word) := (w.drop (width w)).count true
def load (w : Word) := board (width w) (fst w) (snd w)
def source (w : Word) := root (firstX (fst w)) (firstY (width w) (snd w))
def boot (w : Word) := mark .enter (east (firstX (fst w)))

def maximum (n : Nat) := 3*base n+7*3^n
def boundary (n : Nat) := Race.start (3*maximum n)
def finish (n : Nat) := Race.head (3*maximum n)+3
def span (n : Nat) := (finish n-boundary n).toNat
@[irreducible] def patch (n : Nat) (b : Board) :=
  List.ofFn fun i : Fin (span n) => b.initial (boundary n+i.val)

def install (f : Word → Board) : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start w := boundary (width w)
  data w := patch (width w) (f w)

def code := install load
def accepts (w : Word) := Halts single done (source w)
def detects (w : Word) := detector.eventually (code.row w)

variable {n i j : Nat}

theorem bounds (w : Word) : fst w≤width w ∧ snd w≤width w := by
  have a : fst w≤(w.take (width w)).length := List.count_le_length
  have b : snd w≤(w.drop (width w)).length := List.count_le_length
  simp only [List.length_take,List.length_drop,width] at *
  omega

theorem ready (w : Word) :
    Fit (load w) (width w) (fst w) (snd w) (firstX (fst w)) (firstY (width w) (snd w)) :=
  grid (bounds w).1 (bounds w).2

theorem area (l : i≤n) (r : j≤n) :
    (board n i j).h≤maximum n ∧ (board n i j).u≤maximum n := by
  have p : 3^i≤3^n := Nat.pow_le_pow_right (by decide) l
  have q : 3^j≤3^n := Nat.pow_le_pow_right (by decide) r
  dsimp [board,maximum,firstY,firstX];omega

theorem installed (f : Word → Board) (w : Word)
    (l : (f w).h≤maximum (width w)) (r : (f w).u≤maximum (width w)) :
    (install f).row w=(f w).initial := by
  funext i
  rw [Encoding.row]
  dsimp only [install]
  split
  · rename_i a
    rw [Stop.exterior_read,Board.initial,March.physical,
      Race.outside _ _ _ (by unfold boundary Race.start at a;unfold Race.start;omega),ether]
    apply Queue.Flare.same
    unfold boundary Race.start at *
    omega
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show boundary (width w)+↑(i-boundary (width w)).toNat=i by omega]
  rename_i a
  simp only [patch,List.length_ofFn,span] at a
  rw [Board.initial,March.physical,Race.blank _ _ _
    (by unfold finish head at *;omega)]
  simp [Watched.code,Period.read]

theorem encoded (w : Word) : code.row w=(load w).initial := by
  have a := area (bounds w).1 (bounds w).2
  exact installed _ _ a.1 a.2

theorem realizes (w : Word) : accepts w ↔ detects w := by
  rw [detects,encoded];exact (ready w).realizes

theorem classification (w : Word) : detects w ↔ snd w≤fst w := by
  rw [detects,encoded];exact (ready w).signal

theorem uniform (w : Word) :
    code.start w=boundary (width w) ∧ (code.data w).length=span (width w) := by
  refine ⟨rfl,?_⟩
  change (patch (width w) (load w)).length=_
  rw [patch,List.length_ofFn]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
