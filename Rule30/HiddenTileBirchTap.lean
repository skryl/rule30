import Rule30.HiddenTileBirchChain
import Rule30.CompassQueueFlareLateParse

/-! Full parses on actual moving bands of the successive physical
stages. A calibration clock supplies references. Every tested cell
comes from the unmodified orbit. -/
namespace Rule30.HiddenTile.Birch
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock precision)
open Flare.Retry (middle last child input program)
open Reed (launchClock)
open Ruler (frame)
open Watched.Control.Motion.Vault.Ray (walk)
open Rotor.Front.Pair.Compass.Pulse (Word)

def bottom (a b : Bool) := if a then (if b then 47 else 41) else (if b then 46 else 47)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem moved : ∀ a b,let u := Reed.seed a b >>> bottom a b
    walk u ((launchClock a b).P*2^12)=u ^^^ 1 := by
  decide +kernel

theorem tap12 (a b : Bool) : (launchClock a b).tap 12=↑(bottom a b) := by
  have h : Fast.Top (Reed.start a b) 0 (Reed.seed a b) := by
    intro i
    rw [Int.zero_add]
    exact Reed.row.reads _ (i+1) i (by omega)
  rw [←Int.zero_add (↑(bottom a b):Int)]
  refine (launchClock a b).locate (h.higher (bottom a b)) 12 ?_
  exact moved a b

variable {a b : Bool} {x y : Row} {n j : Nat} {w : Word}

theorem Ready.tape (r : Ready x a b y) (e : (launchClock a b).E+n=launch j w)
    (l : n≤395) (g : precision j w≤12) :
    (launchClock a b).parse (frame x (2*n)) j w=true := by
  let q := launchClock a b
  have v := (q.parsed e j w).mpr ⟨rfl,rfl⟩
  change q.parse _ _ _=_
  rw [Clock.parse,Clock.check,q.band] at v ⊢
  intro i p s
  have u := Int.lt_of_le_of_lt (Flare.Late.contained q g) p
  rw [show q.tap 12=↑(bottom a b) from tap12 a b] at u
  change i≤80 at s
  apply Eq.trans _ (v i p s)
  exact r.agree (2*n) (i+↑(2*n:Nat)) (by omega) (by omega)

theorem Ready.table (r : Ready x a b y) (n : Nat) (l : n≤395) :
    (launchClock a b).table 1 (frame x (2*n))=[true] := by
  let q := launchClock a b
  have z : q.table 1 (q.row n)=[true] := q.rawRead (Reed.loaded a b) n
  apply Eq.trans _ z
  unfold Clock.table
  congr 1
  funext i
  have h : i.val<1 := i.isLt
  change frame (frame x (2*n)) 1 (80+1+↑i.val)=
    frame (frame (Reed.start a b) (2*n)) 1 (80+1+↑i.val)
  rw [←Ruler.add,←Ruler.add]
  exact r.agree _ _ (by omega) (by omega)

end Rule30.HiddenTile.Birch
