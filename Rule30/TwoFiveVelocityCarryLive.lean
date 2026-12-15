import Rule30.TwoFiveVelocityCarry

/-! A multi-digit conditional subtraction physically controls
a second write via the chosen interval. The original borrow remains
available as a separate guarded bit at the end. -/
namespace Rule30.Two.Feedback.Five.Arrival.Carry
open Rotor.Front.Pair.Compass
open Routing.Op (LeftEq Pins)
open Ruler (frame)
open Adaptive (station rays duration)

def phase (m : Nat) (a b c : Bool) := Velocity.feed (size (4*m)) (tape a b c)
def out (x : Row) (m : Nat) := Guarded.after x (duration (4*m) (x 0)) (rays (4*m))

variable {x : Row} {a b c : Bool} {m : Nat}

theorem ready (h : Pins x (rays (4*m)+3) (phase m a b c)) (g : x 1=true) (pos : 0<m) :
    Velocity.observe x (size (4*m)) ∧ Loaded (station x (4*m)) a b c := by
  let z : Row := fun j => if j<0 then phase m a b c j else x j
  have same (j : Int) (lo : -(↑(rays (4*m)+3:Nat):Int)≤j) : x j=z j := by
    unfold z
    split
    · exact h _ lo (by assumption)
    rfl
  have eq (i : Nat) (hi : i≤size (4*m)) (j : Int) (lo : -7572≤j) :
      checkpoint (Velocity.head x) i j=checkpoint (Velocity.head z) i j := by
    rw [Adaptive.atStation,Adaptive.atStation]
    exact Ruler.same same _ _ (by unfold rays;omega)
  have l : LeftEq z (Velocity.feed (size (4*m)) (tape a b c)) := fun _ hi => if_pos hi
  have guard : z 1=true := (same _ (by omega)).symm.trans g
  have len : 0<size (4*m) := by have := Arrival.size.eq (n:=4*m) (by omega);omega
  constructor
  · intro i gt le
    have r := Velocity.all l guard _ gt le
    rw [←same 0 (by omega)] at r
    exact r.copy (fun _ hi => eq _ le _ (by omega))
  have s := (Velocity.route len l guard).2
  exact fun j lo hi => (eq _ (Nat.le_refl _) _ lo).trans (s j hi)

structure Result (x : Row) (m : Nat) (a b c : Bool) : Prop where
  motion : Adaptive.Timed x (4*m)
  write : out x m (-3)=(a ^^ (x 0 && decide (m%2=1) && !c))
  middle : out x m (-2)=b
  control : out x m (-1)=c
  returned : out x m 0=x 0
  guard : out x m 1=true

theorem transfer (h : Pins x (rays (4*m)+3) (phase m a b c)) (g : x 1=true)
    (pos : 0<m) : Result x m a b c := by
  obtain ⟨v,r⟩ := ready h g pos
  have len : 0<size (4*m) := by have := Arrival.size.eq (n:=4*m) (by omega);omega
  have eq : 4*choose (x 0) m=choose (x 0) (4*m) := by cases x 0 <;> rfl
  have t : Record (size (4*choose (x 0) m)) (station x (4*m)) := by
    rw [show size (4*choose (x 0) m)=Velocity.magnitude (x 0) (size (4*m)) by
      cases x 0 <;> rfl]
    exact v _ len (Nat.le_refl _)
  have s := r.send t
  dsimp only at s
  rw [resume.actual,station,Adaptive.atStation,Guarded.after_after,eq,
    show decide (0<choose (x 0) m)=x 0 by cases x 0 <;> simp [choose,pos],
    show decide (choose (x 0) m%2=1)=(x 0 && decide (m%2=1)) by
      cases x 0 <;> simp [choose]] at s
  rw [eq] at t
  exact ⟨⟨v,fun _ hi => (Equipped.tap r).command t hi⟩,s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2⟩

def span (d : Rearm.Command) (m : Nat) := d.cells+(rays (4*m)+3)
def input (d : Rearm.Command) (m : Nat) (a b c q : Bool) : Row := fun j =>
  if j< -(span d m:Int) then false
  else Velocity.wire (d.tile.make (phase m a b c)) q j

theorem physical (d : Rearm.Command) (m : Nat) (x : Row) (j : Int) :
    let t := d.ticks+duration (4*m) (d.tile.exit x 0)
    out (d.tile.exit x) m j=run x t (j+t-↑(d.cells+rays (4*m):Nat)) := by
  dsimp only
  rw [out,Guarded.Tile.exit,Guarded.after_after,Guarded.after,Rotor.Front.shift,frame]
  change run x (d.ticks+duration (4*m) (d.tile.exit x 0))
    (j+ -↑(d.cells+rays (4*m):Nat)+↑(d.ticks+duration (4*m) (d.tile.exit x 0):Nat))=_
  rw [show j+ -↑(d.cells+rays (4*m):Nat)+↑(d.ticks+duration (4*m) (d.tile.exit x 0):Nat)=
    j+↑(d.ticks+duration (4*m) (d.tile.exit x 0):Nat)-↑(d.cells+rays (4*m):Nat) by omega]
  rfl

theorem arithmetic (d : Rearm.Command) (pos : 0<m) (a b c q : Bool) :
    let u := input d m a b c q
    let y := d.tile.exit u
    Rearm.Step (Rearm.align u d) d ∧ y 0=(!q && decide (d.a=0)) ∧
      y 1=true ∧ Result y m a b c := by
  let u := input d m a b c q
  have l : Pins u (d.cells+(rays (4*m)+3)) (d.tile.make (phase m a b c)) := by
    intro j lo hi
    rw [show u j=input d m a b c q j by rfl,input,span,
      if_neg (by omega),Velocity.wire,if_pos hi]
  have guard : u 1=true := by
    unfold u input
    rw [if_neg (by omega),Velocity.wire];rfl
  have e : u 0=q := by simp [u,input,Velocity.wire]
  obtain ⟨s,h,z,g⟩ := (Adaptive.debit d).send (w:=rays (4*m)+3) (x:=u)
    (y:=phase m a b c) l guard
  rw [e] at z
  exact ⟨s,z,g,transfer h g pos⟩

theorem single (d : Rearm.Command) (m : Nat) (a b c : Bool) (j : Int) :
    input d m a b c false j≠input d m a b c true j ↔ j=0 := by
  by_cases h : j=0 <;> simp [input,Velocity.wire,h]

theorem blank (d : Rearm.Command) (m : Nat) (a b c q : Bool) (j : Int)
    (hi : j< -(span d m:Int) ∨ 1<j) : input d m a b c q j=false := by
  rw [input]
  split
  · rfl
  rw [Velocity.wire,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

end Rule30.Two.Feedback.Five.Arrival.Carry
