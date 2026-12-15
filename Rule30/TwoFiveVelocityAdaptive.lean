import Rule30.TwoFiveVelocityResume

/-! Finite programs in which different working times can lead back
to the same tape. The compiler uses the remaining tape width and
does not take the input bit or any subsequent branch as an argument. -/
namespace Rule30.Two.Feedback.Five.Adaptive
open Routing.Op (Pins)
open Guarded (after)
open Rotor.Front (shift)

structure Card where
  cells : Nat → Nat
  ticks : Nat → Bool → Nat
  act : Bool → Bool
  make : Nat → Row → Row
  observed : Nat → Row → Prop
  send : ∀ {w : Nat} {x y : Row}, Pins x (cells w+w) (make w y) → x 1=true →
    let z := after x (ticks w (x 0)) (cells w)
    observed w x ∧ Pins z w y ∧ z 0=act (x 0) ∧ z 1=true

def cells : List Card → Nat
  | [] => 0
  | d::ds => d.cells (cells ds)+cells ds

def ticks : List Card → Bool → Nat
  | [],_ => 0
  | d::ds,q => d.ticks (cells ds) q+ticks ds (d.act q)

def compute : List Card → Bool → Bool
  | [],q => q
  | d::ds,q => compute ds (d.act q)

def tape : List Card → Row
  | [] => fun _ => false
  | d::ds => d.make (cells ds) (tape ds)

def input (ds : List Card) (q : Bool) : Row := fun j =>
  if j< -(cells ds:Int) then false else Velocity.wire (tape ds) q j

def Valid (x : Row) : List Card → Prop
  | [] => x 1=true
  | d::ds =>
    let z := after x (d.ticks (cells ds) (x 0)) (d.cells (cells ds))
    x 1=true ∧ d.observed (cells ds) x ∧ z 0=d.act (x 0) ∧ Valid z ds

theorem runTape {x : Row} (ds : List Card) (a : Pins x (cells ds) (tape ds))
    (g : x 1=true) :
    let z := after x (ticks ds (x 0)) (cells ds)
    Valid x ds ∧ z 0=compute ds (x 0) ∧ z 1=true := by
  induction ds generalizing x with
  | nil => simp [ticks,cells,Valid,compute,after,Ruler.origin,shift,g]
  | cons d ds ih =>
    rw [cells,tape] at a
    obtain ⟨v,l,b,h⟩ := d.send a g
    obtain ⟨u,e,f⟩ := ih l h
    dsimp only
    rw [ticks,cells,compute,←Guarded.after_after,←b]
    exact ⟨⟨g,v,b,u⟩,e,f⟩

theorem execute (ds : List Card) (q : Bool) :
    let x := input ds q
    let z := after x (ticks ds q) (cells ds)
    Valid x ds ∧ x 0=q ∧ z 0=compute ds q ∧ z 1=true := by
  have a : Pins (input ds q) (cells ds) (tape ds) := by
    intro j lo hi
    rw [input,if_neg (by omega),Velocity.wire,if_pos hi]
  have e : input ds q 0=q := by simp [input,Velocity.wire]
  have g : input ds q 1=true := by
    rw [input,if_neg (by omega),Velocity.wire];rfl
  have h := runTape ds a g
  rw [e] at h
  exact ⟨h.1,e,h.2⟩

theorem one (ds : List Card) (j : Int) : input ds false j≠input ds true j ↔ j=0 := by
  by_cases h : j=0
  · simp [input,Velocity.wire,h]
  simp [input,Velocity.wire,h]

theorem blank (ds : List Card) (q : Bool) (j : Int) (hj : j< -(cells ds:Int) ∨ 1<j) :
    input ds q j=false := by
  rw [input]
  split
  · rfl
  rw [Velocity.wire,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

/-- Fixed-time operations remain available. -/
def ordinary (d : Guarded.Tile) : Card where
  cells _ := d.cells
  ticks _ _ := d.ticks
  act := d.act
  make _ := d.make
  observed _ x := ∃ z, (∀ j≥ -(d.cells:Int), x j=z j) ∧ d.Observed z
  send := by
    intro w x y a g
    let z : Row := fun j => if j<0 then d.make y j else x j
    have same (j : Int) (lo : -(↑(d.cells+w:Nat):Int)≤j) : x j=z j := by
      unfold z
      split
      · exact a j lo (by assumption)
      rfl
    have high : z 1=true := (same _ (by omega)).symm.trans g
    obtain ⟨v,l,b,c⟩ := d.send (y:=y) (fun _ hi => if_pos hi) high
    have low (j : Int) (lo : -(w:Int)≤j) :
        after x d.ticks d.cells j=after z d.ticks d.cells j :=
      Ruler.same same _ _ (by omega)
    exact ⟨⟨z,fun j hj => same _ (by omega),v⟩,
      fun j lo hi => (low _ lo).trans (l _ hi),
      (low _ (by omega)).trans b,(low _ (by omega)).trans c⟩

/-- The full arithmetic operation occurs inside the finite strip. -/
def debit (d : Rearm.Command) : Card where
  cells _ := d.cells
  ticks _ _ := d.ticks
  act := d.apply
  make _ := d.tile.make
  observed _ x := Rearm.Step (Rearm.align x d) d
  send := by
    intro w x y a g
    refine ⟨?_,((ordinary d.tile).send (w:=w) (x:=x) (y:=y) a g).2⟩
    apply Rearm.Loaded.step
    apply Rearm.present
    · intro i lo hi
      have l := Rearm.width d
      change Pins x (d.cells+w) (Rearm.tile d y) at a
      rw [Rearm.align,shift,a _ (by omega) (by omega),Rearm.tile,shift,
        show i+ -Rearm.pin d.count+Rearm.pin d.count=i by omega]
      exact FromRay.high _ _ _ _ _ lo
    rw [Rearm.align,shift,show Rearm.pin d.count+1+ -Rearm.pin d.count=1 by omega,g]

end Rule30.Two.Feedback.Five.Adaptive
