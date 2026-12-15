import Rule30.CompassBellCrestDrain

/-!
The complete installation has the same blank and 143-cell tails
for all tables and inputs. The finite patch stores the compiled table
and input in persistent positions. It also starts the carrier at
exactly the half-period required by the first-collision rule.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

open Port (margin radius endAt patch beyond tag)

def scale (d : Word) := margin d/6+1

variable (p : Target) (w : Word)

def B := scale (tag p w)
def age := cycle (base (B p w) w)
def initial := board (B p w) (tag p w) w
def bound := radius (tag p w) (age p w)

theorem ready (ne : w≠[]) : Ready (B p w) (tag p w) w :=
  ⟨Nat.succ_pos _,by unfold B scale;omega,ne⟩

def install (p : Target) : Encoding where
  left := Watched.code.right
  right := HeadPilot.background
  start w := -↑(bound p w)
  data w := patch (tag p w) (age p w)

theorem installed : (install p).row w=initial p w := by
  let d := tag p w
  let t := age p w
  funext i
  rw [Encoding.row]
  change (if i< -↑(radius d t) then Watched.code.right.read (-↑(radius d t)-i-1).toNat else
    let k := (i- -↑(radius d t)).toNat
    if h : k<(patch d t).length then (patch d t).get ⟨k,h⟩
    else HeadPilot.background.read (k-(patch d t).length))=frame (master d) t i
  split
  · rename_i a
    rw [Port.support _ _ _ a]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (↑(i- -↑(radius d t)).toNat:Int)-↑(radius d t)=i by omega]
  rename_i a
  have e : 0<endAt t := by unfold endAt;omega
  simp only [patch,List.length_ofFn] at a ⊢
  rw [←beyond d t,show endAt t+↑((i- -↑(radius d t)).toNat-
    (endAt t+↑(radius d t)).toNat:Nat)=i by omega]


theorem calibration :
    Port.query (bound p w) (initial p w)=(p,w) := by
  have g := Port.length_bound (tag p w)
  unfold initial board entry
  exact Port.reads p w _ (by unfold bound radius;omega)

theorem atOpening (ne : w≠[]) (j : Nat) :
    frame (initial p w) (tick (B p w) p w j)=row (B p w) p j (steps p w j) w := by
  rw [initial,board,entry,←Ruler.add,(ready p w ne).ages p j]
  rfl

theorem seen (ne : w≠[]) (j : Nat) :
    let u := tick (B p w) p w j
    readout (B p w) (bound p w+2*u) (frame (initial p w) u)=⟨p,w,j,steps p w j⟩ := by
  dsimp only
  rw [atOpening p w ne]
  apply decoded
  rw [←atOpening p w ne]
  exact Span.widened (Port.support (tag p w) (age p w)) _

theorem invariant (ne : w≠[]) (j : Nat) :
    let u := tick (B p w) p w j
    readout (B p w) (bound p w+2*u) (frame ((install p).row w) u)=
      ⟨p,w,j,(iterateSource CTS.next (CTS.initial p.prog w) j).tape⟩ := by
  rw [installed]
  exact (seen p w ne j).trans (congrArg (fun v => Port.Signal.Data.mk p w j v)
    (Port.Signal.correspondence p w j).1.symm)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
