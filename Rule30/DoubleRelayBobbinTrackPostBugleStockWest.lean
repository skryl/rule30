import Rule30.DoubleRelayBobbinTrackPostBugleStockReport
import Rule30.DoubleRelayBobbinTrackPostBugleStockRecovery

/-! A common western stock of exactly 101 bits, independent of
distance, script length, script contents and the two input cells. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (found)
open Flight (marker report)
open Rotor.Front.Pair.Compass (stock bit)
open Rotor.Front.Pair.Compass.SixRecovery (recover cost)
open ForwardLoom.Selvedge (background)
open Ruler (frame)

def landing (k : Nat) (s : List Bool) := startTime k s+Selvedge.offset (clocks k s)
def extra (t : Nat) := cost t + (24*t-cost t)%101
def margin (k : Nat) (s : List Bool) := 3966+landing k s+extra (landing k s)
def width (k : Nat) (s : List Bool) := margin k (held s)+165+k

variable {x : Row} {k : Nat} {s : List Bool} {a b : Bool}

theorem small (k : Nat) (s : List Bool) : extra (landing k s)≤6*landing k s := by
  have u : 16702≤landing k s := by unfold landing Selvedge.offset;omega
  have := Rotor.Front.Pair.Compass.SixRecovery.bound (landing k s)
  unfold extra
  omega

theorem aligned (k : Nat) (s : List Bool) :
    landing k s%101=25 ∧ margin k s%101=46 := by
  have e := Selvedge.padding (startTime k s)
  have h : landing k s%101=25 := by unfold landing clocks;omega
  have := small k s
  unfold margin extra at *
  exact ⟨h,by omega⟩

theorem budget (k : Nat) (s : List Bool) :
    width k s≤450521*k+970396*s.length+1155015 := by
  have e := (Selvedge.padding (startTime k (held s))).1
  change clocks k (held s)≤100 at e
  have q := small k (held s)
  rw [width,margin]
  have u : landing k (held s)=64360*k+138628*(s.length+1)+482+16702+86*clocks k (held s) := by
    rw [landing,Selvedge.offset,startTime,size,Nat.add_assoc (64360*k+138628*(s.length+1)+482) 16702]
  omega

theorem released (g : Launch x k s a b) (l : 0<k) :
    Armed (run x (startTime k s)) (Selvedge.finish (clocks k s))
      (Gate.branch (accum s (a && b) s.length)) := by
  rw [startTime,Nat.add_assoc,run_add]
  exact final (receipt g l)

theorem exit (g : Launch x k s a b) (l : 0<k) (j : Int) (u : j< -3966) :
    run x (landing k s) j=stock 61 (j-1) := by
  have h := (Selvedge.release (released g l)).base (j-1) (by omega)
  rw [view,show (1:Int)+(j-1)=j by omega,Fixed.lower,if_pos (by omega),←run_add] at h
  exact h

theorem west (g : Launch x k s a b) (l : 0<k) (j : Int) (u : j< -↑(margin k s)) :
    x j=background j := by
  have a := (aligned k s).1
  have e := recover (view x (-16)) (landing k s) (-3966+16-↑(landing k s))
  have z : ∀r : Int,r< -3966+16-↑(landing k s) →
      Ruler.frame (view x (-16)) (landing k s) r=stock (landing k s) r := by
    intro r h
    rw [Ruler.frame,HiddenTile.Fir.view_run,view,exit g l _ (by omega),stock,stock]
    exact bit.same (by omega)
  have v := e z (j+16) (by unfold margin extra at u;omega)
  rwa [view,show (-16:Int)+(j+16)=j by omega] at v

theorem literal (k : Nat) (s : List Bool) (j : Int) (h : j< -↑(margin k s)) :
    Selvedge.left.read (-↑(margin k s)-j-1).toNat=background j := by
  have a := (aligned k s).2
  simp only [Selvedge.left,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
    background,stock]
  exact bit.same (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
