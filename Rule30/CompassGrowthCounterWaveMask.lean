import Rule30.CompassGrowthCounterWaveLink

/-!
When the auxiliary ray is high, erasing the final marker has
no effect strictly below that ray at the write tick. At odd
distance the one possible extra change is masked by that high bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
open Ruler (frame)
open Pulse (Path)

theorem mask {r w : Int} {z : Row} {t : Nat} (p : Path z r w true)
    (b : z r=true) (e : r+2*(t:Int)=w ∨ r+2*(t:Int)=w+1) :
    ∀ i<r, frame (Pulse.Socket.replace z w false) t i=frame z t i := by
  let v := Pulse.Socket.replace z w false
  have clear (s : Nat) (i : Int) (u : i+2*↑s<w) : frame v s i=frame z s i := by
    apply Pulse.cone
    intro j _ h
    rw [show v=Pulse.Socket.replace z w false from rfl,Pulse.Socket.replace,if_neg (by omega)]
  intro i hi
  by_cases h : i+2*↑t<w
  · exact clear t i h
  have g := p.order
  have a : i+1=r := by omega
  cases t with
  | zero => omega
  | succ t =>
    have low : frame z t r=true := by
      rw [Pulse.hold (fun j l u => p.gap j l (by omega)),b]
    change frame v (t+1) i=_
    rw [Pulse.update,Pulse.update,a,clear _ i (by omega),clear _ r (by omega),low]
    simp

variable (x y : Nat)

def anchor := offset x y+↑(2*y:Nat)
def contact := anchor x y+tip (layout (x+y))
def edited := Pulse.Socket.replace (run (seed x y) (2*y)) (contact x y) false
def erased := Pulse.Socket.replace (onRay x y (2*y)) (tip (layout (x+y))) false

theorem changed (t : Nat) (i : Int) :
    frame (erased x y) t i=run (edited x y) t (anchor x y+i+↑t) := by
  have h : erased x y=PhaseReader.atSite (edited x y) (anchor x y) := by
    funext j
    change (if j=tip (layout (x+y)) ∨ j=tip (layout (x+y))+1 then false else
      run (seed x y) (2*y) (anchor x y+j))=_
    rw [PhaseReader.atSite,edited,Pulse.Socket.replace,contact]
    split <;> split <;> first | rfl | omega
  rw [h,frame,PhaseReader.shift,Int.add_assoc]

theorem ordinary (t : Nat) (i : Int) :
    frame (onRay x y (2*y)) t i=run (seed x y) (2*y+t) (anchor x y+i+↑t) := by
  change frame (PhaseReader.atSite (run (seed x y) (2*y)) (anchor x y)) t i=_
  rw [frame,PhaseReader.shift,run_add,Int.add_assoc]

theorem location :
    let q := layout (x+y)
    anchor x y+q.aux 0+↑(lag q)=target x y ∧
      ↑(lag q)+1<contact x y := by
  let q := layout (x+y)
  have a : anchor x y+q.aux 0+↑(lag q)=target x y := by
    unfold anchor offset edge delay q
    omega
  have b : 13≤target x y := by unfold target Queue.Flare.terminal Queue.Flare.gate;omega
  have c := position q
  change _ ∧ ↑(lag q)+1<anchor x y+tip q
  exact ⟨a,by omega⟩

theorem shielded (b : odd y=true) :
    let q := layout (x+y)
    let z := run (edited x y) (lag q)
    Queue.Flare.Socket z (station x y) ∧ z (target x y)=true := by
  let q := layout (x+y)
  obtain ⟨_,g,u,c,_⟩ := written x y
  have a := (location x y).1
  have f := g.diagnostic
  rw [(delivered _ y).1,c,b,Bool.not_not] at f
  constructor
  · apply below (armed x y)
    intro i hi
    let j := i-↑(lag q)-anchor x y
    have h : j<q.aux 0 := by
      change anchor x y+q.aux 0+↑(lag q)=target x y at a
      change i<target x y at hi
      unfold j
      omega
    have v : frame (erased x y) (lag q) j=frame (onRay x y (2*y)) (lag q) j :=
      mask g (u.trans b) (position q) j h
    rw [changed,ordinary,show anchor x y+j+↑(lag q)=i by unfold j;omega] at v
    rw [←(restored x y).1]
    exact v
  rw [←a,←changed]
  exact f

theorem before {t : Nat} (h : t<lag (layout (x+y))) :
    ¬detector.fires (run (edited x y) t) := by
  have e := (location x y).2
  have a : ∀ i : Int, i≤1 → run (edited x y) t i=run (seed x y) (2*y+t) i := by
    intro i hi
    rw [run_add]
    apply light_cone
    intro j _ u
    rw [edited,Pulse.Socket.replace,if_neg (by omega)]
  rw [fires,Queue.Flare.lit,a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide)]
  exact fun v => safe x y (show 2*y+t≤delay x y by unfold delay;omega) ((fires _).mpr v)

theorem suppressed (b : odd y=true) : ¬detector.eventually (edited x y) := by
  rintro ⟨t,h⟩
  let u := lag (layout (x+y))
  by_cases e : t<u
  · exact before x y e h
  rw [show t=u+(t-u) by omega,run_add] at h
  have g := shielded x y b
  exact g.1.silent g.2 ⟨_,(fires _).mp h⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
