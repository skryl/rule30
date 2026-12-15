import Rule30.TwoFiveVelocityRead

/-! For an arbitrary number m of observations, the magnitude is
either zero or grows through 1, ..., m. The measured zero flag
then starts any next arithmetic command. -/
namespace Rule30.Two.Feedback.Five.Velocity
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Routing.Op (LeftEq Pins)
open Ruler (frame)

def observe (x : Row) (m : Nat) :=
  ∀ i, 0<i → i≤m → Record (magnitude (x 0) i) (checkpoint (head x) i)

def loadTile (m : Nat) (y : Row) := feed m (boundary y)

variable {x y : Row} {n m : Nat}

theorem all (l : LeftEq x (feed m y)) (g : x 1=true) : observe x m := by
  have l' : LeftEq (replace x) arm := fun _ hi => if_pos hi
  have g' : replace x 1=true := (if_neg (by decide : ¬(1:Int)<0)).trans g
  have r := lanes l' g'
  rw [show replace x 0=x 0 by simp [replace]] at r
  intro i pos le
  apply (read r pos).copy
  intro j hi
  exact Ruler.same (commonUpper l g) _ _ (by omega)

private theorem installPins (d : Row) (w t : Nat) (p : Pins x n y) :
    Pins (FromRay.install d (-↑w) t x) (w+n) (FromRay.install d (-↑w) t y) := by
  let op := FromRay.wide d (-↑w) t
  have safe : op.Safe := by
    refine ⟨Nat.le_refl _,Nat.le_refl _,?_⟩
    intro i j
    simp [Routing.Op.guard,op,Packet.agree,Routing.Op.reach,FromRay.wide,Plan.Packed.ones]
  intro i lo hi
  rw [FromRay.install,FromRay.install]
  split
  · exact Routing.Op.preserve safe p _
      (by change -(↑(2*t+n:Nat):Int)≤_;omega) (by omega)
  rfl

theorem loadTile.preserve (pos : 0<m) (p : Pins x n y) :
    Pins (loadTile m x) (144+940*m+n) (loadTile m y) := by
  have keep : Pins (below m (boundary x)) (940*m+(1+n)) (below m (boundary y)) := by
    rw [below,below,show (-940:Int)*m= -↑(940*m:Nat) by omega]
    exact installPins _ _ _ (boundary.preserve p)
  have u : Pins (fun j => below m (boundary x) (j-13)) (940*m-12+n)
      (fun j => below m (boundary y) (j-13)) :=
    fun i lo hi => keep (i-13) (by omega) (by omega)
  rw [show 144+940*m+n=156+(940*m-12+n) by omega]
  exact installPins prototype 156 78 u

theorem transmit (pos : 0<m) (l : LeftEq x (loadTile m y)) (g : x 1=true) :
    let z := Guarded.after x (82+820*m) (144+940*m)
    observe x m ∧ LeftEq z y ∧ z 0=(!x 0) ∧ z 1=true := by
  obtain ⟨a,b⟩ := route pos l g
  have out := readout a b
  have eq : checkpoint (head x) m=Guarded.after x (78+820*m) (143+940*m) := by
    rw [←Guarded.after_after]
    unfold checkpoint head Guarded.after
    simp [Int.neg_mul]
  rw [eq,Guarded.after_after,show 78+820*m+4=82+820*m by omega,
    show 143+940*m+1=144+940*m by omega,
    show decide (magnitude (x 0) m=0)=(!x 0) by
      cases x 0 <;> simp [magnitude,show m≠0 by omega]] at out
  exact ⟨all l g,out⟩

def tile (m : Nat) (pos : 0<m) : Guarded.Tile where
  ticks := 82+820*m
  cells := 144+940*m
  pos := by omega
  act := Bool.not
  make := loadTile m
  Observed x := observe x m
  preserve := loadTile.preserve pos
  send := transmit pos

end Rule30.Two.Feedback.Five.Velocity
