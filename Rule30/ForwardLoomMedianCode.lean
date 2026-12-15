import Rule30.ForwardLoomMedianBridge

/-! The actual encoder. The cuts and inverse horizons use only
the length. There is no control flag, chosen head, moving command
ordinal supplied by a reader, or mask comparison. -/
namespace Rule30.ForwardLoom.Median
open HiddenTile
open Sieve (Bits)
open Ruler (frame)
open Rotor.Front.Pair.Compass (bit)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Fast renaming raw → header

def room : Int := ↑(header program).length+2
def span (d : Nat) := (room-(basis d).tap (address d+1)+ray d).toNat

def stock (d : Nat) := Fir.view (basis d).x ((basis d).tap (address d+1)-cut d)

def physical (d : Nat) (u v : Bits) :=
  Fir.view (Anchor.assemble (stock d) (horizon d) (cut d) (script d u v) (raw d u v)
    (clock d) (port d) (Anchor.west u v)) (Elm.site (date d))

def compile (w : Bits) :=
  physical (depth w) (oneField (depth w) w) (otherField (depth w) w)

def code := Sieve.fixed compile (fun w => span (depth w))

variable {d : Nat} {u v : Bits} (h : Fits d u v)

theorem supply : frame (stock d) (Toll.period*launch 0 (raw d u v))=(plan h).feed := by
  have z : (plan h).q.x=frame (basis d).x (Toll.period*launch 0 (raw d u v)) := by
    rw [←period]
    dsimp only [plan,offered,Focus.age,Clock.row,basis]
  rw [stock,Anchor.view_frame,Toll.Port.feed,z,atCut,localTap]

theorem installed : physical d u v=(plan h).physical := by
  have z := Anchor.attachment (plan h) (schedule h) (atCut h) (supply h)
  rw [atJoin,show (plan h).r.w=script d u v by dsimp only [plan],
    show (plan h).r.out=port d from rfl,show (plan h).west=Anchor.west u v from rfl] at z
  rw [physical,Anchor.assemble,Anchor.advanced,z,Toll.Port.physical,Toll.Port.site,atDate]

private theorem stable {q : Clock} (g : Focus.origin q room) (t : Nat) :
    Focus.origin (Focus.age q t) room :=
  ⟨g.1,fun i l => Focus.blank q room g (q.P*t) i l⟩

theorem space : Focus.origin (plan h).q room :=
  stable (stable (Focus.room (header program)) (shift d)) _

include h

theorem exterior (i : Int) (l : i<0) : physical d u v i=Oak.left.read (0-i-1).toNat := by
  rw [Oak.left_read,installed h]
  exact ((plan h).left i l).trans (bit.same (by omega))

theorem rightmost (i : Int) (l : ↑(span d)≤i) : physical d u v i=false := by
  rw [installed h]
  apply (plan h).blank room (space h)
  rw [atStart]
  unfold span at l
  omega

theorem prepared : compile (raw d u v)=physical d u v := by
  rw [compile,recovered h,(fields h).1,(fields h).2]

theorem geometry : (code.data (raw d u v)).length=span d := by
  simp only [code,Sieve.fixed,List.length_ofFn,recovered h]

omit h in
private theorem pack (f : Bits → Row) (sizes : Bits → Nat) (w : Bits) (n : Nat)
    (x : Row) (e : sizes w=n) (p : f w=x) (a : ∀ i<0,x i=Oak.left.read (0-i-1).toNat)
    (r : ∀ i : Int,↑n≤i → x i=false) : (Sieve.fixed f sizes).row w=x := by
  funext i
  rw [Encoding.row]
  simp only [Sieve.fixed,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,e,p]
  split
  · exact (a _ (by assumption)).symm
  split
  · rw [show (↑(i-0).toNat:Int)=i by omega]
  rw [r _ (by omega)]
  simp [Period.read]

theorem built : code.row (raw d u v)=physical d u v :=
  pack compile (fun w => span (depth w)) _ _ _ (congrArg span (recovered h))
    (prepared h) (exterior h) (rightmost h)

theorem row : code.row (raw d u v)=(plan h).physical := (built h).trans (installed h)

end Rule30.ForwardLoom.Median
