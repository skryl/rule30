import Rule30.CopperAtlasResult

/-! Generic two-date mounting for a moving queue. The only source hypotheses are a finite live prefix and the two actual decision bits at its end. -/
namespace Rule30.Copper.Track
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move elapsed)
open Duo (active negative)
open Dart (Ray)
set_option maxRecDepth 4096
open Atlas (shiftFlip depth bank rate rank prior advanceBank shiftFrame)

/-- The early row carries arbitrary chosen bits. The later pair must be
the actual next two symbols on this source run. -/
structure Fixture where
  prog : Program
  input : Word
  index : Nat
  path : Word
  nonempty : 0<path.length
  a : Bool
  b : Bool
  rest : Word
  legal : live prog input (index+path.length+1)
  head : (state prog input (index+path.length)).tape=a::b::rest

namespace Fixture
variable (z₀ : Fixture)
def send := z₀.index+z₀.path.length
def choice := z₀.a::z₀.b::z₀.rest
theorem ready : live z₀.prog z₀.input (z₀.send+1) := z₀.legal
theorem actual : (state z₀.prog z₀.input z₀.send).tape=z₀.choice := z₀.head

def q : GuardFork.Socket := ⟨z₀.prog,z₀.index,0,0⟩
def period := (q z₀).period
def ray := (q z₀).ray
def stride := period z₀*101

theorem positive : 0<period z₀ := (q z₀).clock.positive

theorem below : ray z₀<0 := by
  let r := q z₀
  apply Int.lt_of_not_ge
  intro h
  exact (r.clock.change (r.command+1)).1 (r.clock.fixed _ _ h)

def sample : Ray where
  x := Copper.place (q z₀).base (ray z₀)
  period := period z₀*2^(z₀.index+1)
  flip := by
    have h := shiftFlip ((q z₀).clock.change (z₀.index+1)) (ray z₀)
    change Rightmost _ _ (ray z₀-ray z₀) at h
    rw [Int.sub_self] at h
    exact h

def stage := bank (sample z₀) (z₀.path)
def rawSize := (q z₀).width
def height : Int := ↑(Atlas.depth (sample z₀) (z₀.path))-ray z₀

theorem elevated : 0<height z₀ := by unfold height;have := below z₀;omega

theorem speed : (stage z₀).period=period z₀*2^(z₀.send+1) := by
  rw [stage,rate]
  change period z₀*2^(z₀.index+1)*_=_
  rw [Nat.mul_assoc,←Nat.pow_add,show z₀.index+1+(z₀.path).length=z₀.send+1 by
    unfold send;omega]

theorem top (i : Int) (l : height z₀≤i) :
    (stage z₀).x i=(q z₀).base (i-height z₀) := by
  unfold height at *
  rw [stage,prior _ _ _ (by have := below z₀;omega)]
  change (q z₀).base (ray z₀+(i-↑(Atlas.depth (sample z₀) (z₀.path))))=_
  apply congrArg (q z₀).base;omega

theorem clear (n : Nat) (i : Int) (l : height z₀≤i) :
    frame (stage z₀).x (period z₀*n) i=(q z₀).base (i-height z₀) := by
  have l₁ (j : Int) (m : height z₀≤j) :
      (stage z₀).x j=Copper.place (q z₀).base (-height z₀) j := by
    rw [top z₀ _ m,Copper.place,show -height z₀+j=j-height z₀ by omega]
  rw [Ruler.same l₁ _ _ l,shiftFrame,show -height z₀+i=i-height z₀ by omega]
  exact (q z₀).clock.fixed n _ (show 0≤i-height z₀ by omega)

def reference : Clock :=
  {(q z₀).clock with E:=age 0 (z₀.input)}


theorem referenceTable : Queue.Binary.Loaded (reference z₀) (z₀.prog) := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn]
  change (q z₀).base (0+↑i)=_
  rw [GuardFork.Socket.base,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]
  change ((Queue.Fast.raw (z₀.prog))[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

def strobe := Queue.Binary.elapsed (z₀.prog) (z₀.input)
def time (k : Nat) := stride z₀*strobe z₀ k
def book := time z₀ (z₀.index)
def tick := time z₀ (z₀.send)
def spanTicks := strobe z₀ (z₀.send)-strobe z₀ (z₀.index)
def lag := period z₀*(101*spanTicks z₀)

theorem ordered : book z₀+lag z₀=tick z₀ := by
  have z : strobe z₀ (z₀.index)<strobe z₀ (z₀.send) :=
    Queue.Binary.earlier (referenceTable z₀) rfl
      (fun i h => z₀.ready i (by omega)) (by unfold send;have := z₀.nonempty;omega)
  rw [lag,←Nat.mul_assoc,←stride,book,tick,time,time,←Nat.mul_add,spanTicks,
    Nat.add_sub_of_le (Nat.le_of_lt z)]

end Fixture
end Rule30.Copper.Track
