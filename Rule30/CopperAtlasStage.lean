import Rule30.CopperAtlasMarker

/-! The first generated payload and the later pair live on one clock. The header stays strictly east of every occupied bank rank. -/
namespace Rule30.Copper.Atlas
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
variable (p : Program) (w : Word)
def q : GuardFork.Socket := ⟨program p,index p w,0,0⟩
def period := (q p w).period
def ray := (q p w).ray
def stride := period p w*101

theorem positive : 0<period p w := (q p w).clock.positive

theorem below : ray p w<0 := by
  let r := q p w
  apply Int.lt_of_not_ge
  intro h
  exact (r.clock.change (r.command+1)).1 (r.clock.fixed _ _ h)

def sample : Ray where
  x := Copper.place (q p w).base (ray p w)
  period := period p w*2^(index p w+1)
  flip := by
    have h := shiftFlip ((q p w).clock.change (index p w+1)) (ray p w)
    change Rightmost _ _ (ray p w-ray p w) at h
    rw [Int.sub_self] at h
    exact h

def stage := bank (sample p w) (path p w)
def rawSize := (q p w).width
def height : Int := ↑(depth (sample p w) (path p w))-ray p w

theorem elevated : 0<height p w := by unfold height;have := below p w;omega

theorem speed : (stage p w).period=period p w*2^(send p w+1) := by
  rw [stage,rate]
  change period p w*2^(index p w+1)*_=_
  rw [Nat.mul_assoc,←Nat.pow_add,show index p w+1+(path p w).length=send p w+1 by
    have := pathTime p w;omega]

theorem top (i : Int) (l : height p w≤i) :
    (stage p w).x i=(q p w).base (i-height p w) := by
  unfold height at *
  rw [stage,prior _ _ _ (by have := below p w;omega)]
  change (q p w).base (ray p w+(i-↑(depth (sample p w) (path p w))))=_
  apply congrArg (q p w).base;omega

theorem shiftFrame (x : Row) (d : Int) (k : Nat) (i : Int) :
    frame (Copper.place x d) k i=frame x k (d+i) := by
  rw [frame,Copper.translate,frame,Int.add_assoc]

theorem clear (n : Nat) (i : Int) (l : height p w≤i) :
    frame (stage p w).x (period p w*n) i=(q p w).base (i-height p w) := by
  have l₁ (j : Int) (m : height p w≤j) :
      (stage p w).x j=Copper.place (q p w).base (-height p w) j := by
    rw [top p w _ m,Copper.place,show -height p w+j=j-height p w by omega]
  rw [Ruler.same l₁ _ _ l,shiftFrame,show -height p w+i=i-height p w by omega]
  exact (q p w).clock.fixed n _ (show 0≤i-height p w by omega)

def reference (a b : Bool) : Clock :=
  {(q p w).clock with E:=age 0 (input p w a b)}

variable (a b : Bool)

theorem referenceTable : Queue.Binary.Loaded (reference p w a b) (program p) := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn]
  change (q p w).base (0+↑i)=_
  rw [GuardFork.Socket.base,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]
  change ((Queue.Fast.raw (program p))[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

def strobe := Queue.Binary.elapsed (program p) (input p w a b)
def time (k : Nat) := stride p w*strobe p w a b k
def book := time p w a b (index p w)
def tick := time p w a b (send p w)
def spanTicks := strobe p w a b (send p w)-strobe p w a b (index p w)
def lag := period p w*(101*spanTicks p w a b)

theorem ordered : book p w a b+lag p w a b=tick p w a b := by
  have z : strobe p w a b (index p w)<strobe p w a b (send p w) :=
    Queue.Binary.earlier (referenceTable p w a b) rfl
      (fun i h => ready p w a b i (by omega)) (by unfold send;omega)
  rw [lag,←Nat.mul_assoc,←stride,book,tick,time,time,←Nat.mul_add,spanTicks,
    Nat.add_sub_of_le (Nat.le_of_lt z)]

end Rule30.Copper.Atlas
