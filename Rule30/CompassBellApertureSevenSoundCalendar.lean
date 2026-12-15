import Rule30.CompassBellApertureSevenSoundDiversity

/-! One read on the moving ray. Geometry and time ignore the
neutral prefix bits. Only the reference phase can depend on
those bits, and each active body enters by its own raw rank. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Later
open Rotor.Front.Pair.Compass.Queue
open Flare
open SparseTag

def ref := Focus.Path.seed Extended.prog
def setup (p n r : Nat) : Shell.Choice where
  ref := Focus.age ref (turn p n r)
  k := count p n
  order := Focus.orderOf (Fast.raw Extended.prog)
  power := Focus.power _
def horizon (p n : Nat) := ref.P*Tide.rank p n
def port (p n : Nat) := Shell.base (horizon p n) 0+33
def ray (p n : Nat) := port p n-↑(horizon p n)
def placement (p n r e : Nat) := (setup p n r).mount e (Tide.rank p n)
def input (xs : Bits) (n : Nat) (b : Bool) :=
  placement xs.length n (dial xs n) (Tide.entry xs n b)
def clock (xs : Bits) (n : Nat) (b : Bool) := (input xs n b).clock
def physical (xs : Bits) (n : Nat) (b : Bool) := (input xs n b).physical
def radius : Int := ↑(Fast.raw Extended.prog).length+2

theorem room (p n r : Nat) : Focus.origin (setup p n r).ref radius :=
  ⟨(Focus.room (Fast.raw Extended.prog)).1,fun i l =>
    Focus.blank _ _ (Focus.room (Fast.raw Extended.prog)) (ref.P*turn p n r) i l⟩

def patch (p n r e : Nat) := (setup p n r).strip radius (room p n r) e (Tide.rank p n)
def strip (w : Bits) :=
  patch (Tide.flags w).length (Tide.depth w) (dial (Tide.flags w) (Tide.depth w))
    (Rotor.Front.Pair.Compass.Queue.launch 0 w)
def code := Shell.encode strip
def length (p n : Nat) := (radius-(ref.tap (count p n)-ray p n)).toNat

private theorem packed (s : Shell.Choice) (b : Int) (g : Focus.origin s.ref b) (e u : Nat) :
    (s.strip b g e u).x=(s.mount e u).physical := rfl

private theorem packedWidth (s : Shell.Choice) (b : Int) (g : Focus.origin s.ref b) (e u : Nat) :
    (s.strip b g e u).width=
    (b-(s.ref.tap s.k-(Shell.base (s.ref.P*u) 0+33-↑(s.ref.P*u)))).toNat := rfl

theorem contents (p n r e : Nat) : (patch p n r e).x=(placement p n r e).physical :=
  packed _ _ _ _ _

theorem measure (p n r e : Nat) : (patch p n r e).width=length p n := by
  rw [patch,packedWidth]
  change (radius-((Focus.age ref (turn p n r)).tap (count p n)-ray p n)).toNat=_
  rw [Focus.location];rfl

variable (xs : Bits) (n : Nat) (b : Bool)

theorem encoded : code.row (Tide.raw xs n b)=physical xs n b := by
  rw [code,Shell.encoded,strip,Tide.recover,Tide.scale,contents,physical,input,Tide.entry]

theorem footprint : (code.data (Tide.raw xs n b)).length=length xs.length n := by
  rw [code,Shell.width,strip,Tide.recover,Tide.scale,measure]

theorem loaded : (clock xs n b).Loaded Extended.prog :=
  (setup xs.length n (dial xs n)).loaded
    (Focus.agedLoaded _ _ (Focus.literal Extended.prog)) _ _

theorem position : (clock xs n b).tap (count xs.length n)=ray xs.length n :=
  (input xs n b).selected

theorem entered : Shell.At (physical xs n b) (horizon xs.length n) 0 b :=
  (setup xs.length n (dial xs n)).aim (e:=Tide.entry xs n b)
    (u:=Tide.rank xs.length n) (phase xs n b)

theorem contact :
    let t := horizon xs.length n
    let v := port xs.length n
    (clock xs n b).tap (count xs.length n)+↑t=v ∧ run (physical xs n b) t v=b :=
  ⟨(input xs n b).location,(entered xs n b).2⟩

theorem common {ys : Bits} (c : Bool) (e : xs.length=ys.length) (i : Int)
    (l : i<port xs.length n) :
    let t := horizon xs.length n
    run (physical xs n b) t i=run (physical ys n c) t i := by
  have f := (entered xs n b).1
  have g := (entered ys n c).1
  rw [←e] at g
  let B := Shell.base (horizon xs.length n) 0
  change i<B+33 at l
  by_cases h : i≤B
  · rw [show i=B-↑(B-i).toNat by omega]
    exact (f.1 _).trans (g.1 _).symm
  rw [show i=B+1+↑(i-B-1).toNat by omega]
  exact (f.2 _ (by omega)).symm.trans (g.2 _ (by omega))

theorem released (j : Nat) :
    let x := view (code.row (Tide.raw xs n b)) j
    let t := Shell.date (horizon xs.length n) j
    if b=true then Break x t ∧ Echo.Error x (t+13) ∧ Two.Both x (t+98)
    else Rings x ∧ Echo.steady x ∧ Two.steady x := by
  rw [encoded]
  have a := Shell.across (entered xs n b) j
  rw [Nat.zero_add] at a
  cases b
  · exact ⟨Shell.silent a,Two.multiple a⟩
  exact ⟨Shell.broken a,Two.multiple a⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Later
