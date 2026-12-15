import Rule30.TwoFiveVelocityTape

/-! A sequence of physical arithmetic commands controls a genuine
unbounded Compass magnitude. A finite subsequent Compass program
retains the same two periodic exteriors for both initial inputs. -/
namespace Rule30.Two.Feedback.Five.Velocity
open Rotor.Front (shift)
open Rotor.Front.Pair (Program)
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Guarded (Tile Valid compute ticks cells)

def attach (ds : List Tile) (target : Row) := wire (Guarded.compile ds target)
def out (x : Row) (ds : List Tile) := Guarded.after x (ticks ds) (cells ds)
def time (ds : List Tile) (m : Nat) := ticks ds+78+820*m
def width (ds : List Tile) (m : Nat) := cells ds+143+940*m

def station (x : Row) (ds : List Tile) (m : Nat) :=
  Guarded.after x (time ds m) (width ds m)

def growing (ds : List Tile) := attach ds arm
def machine (ds : List Tile) (p : Program) := attach ds (link p)

theorem next (ds : List Tile) (target : Row) (q : Bool) :
    let x := attach ds target q
    let y := out x ds
    Valid x ds ∧ Routing.Op.LeftEq y target ∧ y 0=compute ds q ∧ y 1=true := by
  obtain ⟨l,u,g⟩ := wire.ready (Guarded.compile ds target) q
  have a := Guarded.go ds l g
  rwa [u] at a

theorem align (x : Row) (ds : List Tile) (m : Nat) :
    checkpoint (head (out x ds)) m=station x ds m := by
  rw [station,time,width,←Guarded.after_after,←Guarded.after_after]
  funext j
  unfold out head checkpoint Guarded.after
  simp [Int.neg_mul]

theorem atSite (x : Row) (ds : List Tile) (m : Nat) (j : Int) :
    station x ds m j=run x (time ds m) (j+time ds m-width ds m) := by
  rw [station,Guarded.after,shift,frame]
  congr 1
  omega

theorem unbounded (ds : List Tile) (q : Bool) (m : Nat) (pos : 0<m) :
    let x := growing ds q
    let b := compute ds q
    Valid x ds ∧ Record (magnitude b m) (station x ds m) ∧
      run x (time ds m) (3+time ds m-width ds m)=(!b) := by
  obtain ⟨s,l,a,g⟩ := next ds arm q
  have h := read (lanes l g) pos
  rw [a,align] at h
  refine ⟨s,h,?_⟩
  have e := h.zero
  rw [atSite] at e
  rw [growing,e]
  cases compute ds q <;> simp [magnitude,show m≠0 by omega]

theorem journey (ds : List Tile) (p : Program) (q : Bool) (m : Nat) :
    let x := machine ds p q
    let b := compute ds q
    Valid x ds ∧ Active p m
      (Rotor.Front.Pair.Compass.count p b.toNat m) (station x ds (m+1)) := by
  obtain ⟨s,l,a,g⟩ := next ds (link p) q
  have h := active l g m
  rw [a,align] at h
  exact ⟨s,h⟩

theorem past {x : Row} {t w : Nat} {a : Int}
    (e : ∀ i<a, Guarded.after x t w i=stock 0 i) (j : Int) (lo : j<a-w-24*t) :
    x j=stock 0 (j+w-11*t) := by
  let d := (11:Int)*t-w
  have far (i : Int) (hi : i<a-11*t) : frame (shift x d) t i=stock t i := by
    have f := e (i+11*t) (by omega)
    rw [Guarded.after,shift,show i+11*↑t+ -↑w=i+d by unfold d;omega] at f
    rw [Rotor.Front.move,shift,f,stock,stock]
    exact bit.same (by omega)
  have u := recover_left _ _ _ far (j-d) (by unfold d;omega)
  rwa [shift,Int.sub_add_cancel,show j-d=j+w-11*t by unfold d;omega] at u

theorem growing.fixed (ds : List Tile) (q : Bool) (j : Int)
    (lo : j< -13-width ds 0-24*time ds 0) :
    growing ds q j=stock 0 (j+width ds 0-11*time ds 0) := by
  apply past _ j lo
  intro i hi
  have a := next ds arm q
  have b := (prepare a.2.1 a.2.2.2).2 i hi
  change station (growing ds q) ds 0 i=_
  rw [←align,checkpoint,Nat.mul_zero,Ruler.origin,shift,Int.natCast_zero,Int.mul_zero,
    Int.add_zero,growing,b,Int.add_sub_cancel]

theorem machine.fixed {p : Program} {m : Nat} (h : Ends p m) (ds : List Tile) (q : Bool)
    (j : Int) (lo : j<0-width ds (m+1)-24*time ds (m+1)) :
    machine ds p q j=stock 0 (j+width ds (m+1)-11*time ds (m+1)) := by
  apply past _ j lo
  intro i hi
  have a := (journey ds p q m).2.2 (-1-i).toNat
  rw [h.clean,show (-1:Int)-↑(-1-i).toNat=i by omega] at a
  exact a

theorem switch (ds : List Tile) (y : Row) (j : Int) :
    attach ds y false j≠attach ds y true j ↔ j=0 := by
  by_cases h : j=0 <;> simp [attach,wire,h]

theorem blank (ds : List Tile) (y : Row) (q : Bool) (j : Int) (hi : 1<j) :
    attach ds y q j=false := by
  rw [attach,wire,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

end Rule30.Two.Feedback.Five.Velocity
