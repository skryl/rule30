import Rule30.CompassBellApertureSevenSoundRotation

/-! One uniform finite-word preparation. The prefix controls the
moving-frame age. Neither tail, width, phase, strobe period, tap
nor registered site is changed when the prefix varies. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Frame
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming launch → ignite
open Flare SparseTag

private theorem agedRoom (q : Fast.Clock) (r : Int) (h : Focus.origin q r) (u : Nat) :
    Focus.origin (Focus.age q u) r :=
  ⟨h.1,fun i l => Focus.blank q r h (q.P*u) i l⟩

theorem room (p n : Nat) : Focus.origin (reference p n).ref Later.radius :=
  agedRoom (Focus.rawOrigin (Fast.raw Extended.prog)) _ (Focus.room _) (calibration p n)

def rawBoard (p n e : Nat) :=
  (reference p n).strip Later.radius (room p n) (factorP*e) (factorP*hold p n)
def length (p n : Nat) := (Later.radius-(Later.ref.tap (Later.count p n)-bare p n)).toNat

private theorem packed (s : Shell.Choice) (b : Int) (g : Focus.origin s.ref b) (e u : Nat) :
    (s.strip b g e u).x=(s.mount e u).physical := rfl

private theorem packedWidth (s : Shell.Choice) (b : Int) (g : Focus.origin s.ref b) (e u : Nat) :
    (s.strip b g e u).width=
    (b-(s.ref.tap s.k-(Shell.base (s.ref.P*u) 0+33-↑(s.ref.P*u)))).toNat := rfl

theorem contents (p n e : Nat) : (rawBoard p n e).x=(board p n e).physical :=
  packed _ _ _ _ _

theorem measure (p n e : Nat) : (rawBoard p n e).width=length p n := by
  rw [rawBoard,packedWidth]
  change (Later.radius-((Focus.age Later.ref (calibration p n)).tap (Later.count p n)-
    Later.line (Later.ref.P*(factorP*hold p n)))).toNat=_
  rw [Focus.location,length,bare,start,period,Nat.mul_assoc]

def patch (xs : Bits) (n e : Nat) :=
  change (rawBoard xs.length n e)
    (by rw [contents];exact prepared _ _ _) (fits xs n)

def strip (w : Bits) :=
  patch (Tide.flags w) (Tide.depth w) (ignite 0 w-inputAge (Tide.flags w))

def code := Shell.encode strip

private theorem shiftedPatch {t d u : Nat} (z : Shell.Strip)
    (a : Shell.Prepared (run z.x t) (Shell.base t 0)) (e : 533*d+u=t) :
    (change z a e).x=Ruler.frame z.x (533*d) ∧ (change z a e).width=z.width := ⟨rfl,rfl⟩

private theorem unroll (xs : Bits) (n e : Nat) :
    (patch xs n e).x=Ruler.frame (board xs.length n e).physical (delay xs) ∧
      (patch xs n e).width=length xs.length n := by
  rw [patch,(shiftedPatch _ _ _).1,(shiftedPatch _ _ _).2,contents,measure]
  exact ⟨rfl,rfl⟩

theorem encoded (xs : Bits) (n : Nat) (b : Bool) :
    code.row (Tide.raw xs n b)=physical xs n b := by
  rw [code,Shell.encoded,strip,Tide.recover,Tide.scale,(unroll _ _ _).1]
  have h : ignite 0 (Tide.raw xs n b)=high xs.length n b+inputAge xs := split _ _ _
  rw [h,Nat.add_sub_cancel]
  rfl

theorem footprint (xs : Bits) (n : Nat) (b : Bool) :
    (code.data (Tide.raw xs n b)).length=length xs.length n := by
  rw [code,Shell.width,strip,Tide.recover,Tide.scale,(unroll _ _ _).2]

end Rule30.Watched.Control.Seven.Edge.Sound.Frame
