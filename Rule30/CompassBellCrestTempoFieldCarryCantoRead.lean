import Rule30.CompassBellCrestTempoFieldCarryCantoRecover

/-! Use a nearer second tap on the one-tick branch. Both operands and the mark are physical samples at fixed sites selected solely by the first bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat origin)


def operand (a : Bool) : Int := if a then -8722 else -8730
def Read (r : Nat → Row) (t : Nat) (a b : Bool) :=
  shot r t ∧ Ping.atSite r t=a ∧ r (t+delay a) (operand a)=b ∧
    r (t+delay a) (-8728)=(a&&b)

def Lane (r : Nat → Row) (n : Nat) (s : Bool) (u : Nat) :=
  ∀t,u≤t →
    let p := clock n t
    Mast.West (view (r t) (-8722)) p ∧
      r t (-8722)=(Mast.fixed s p).testBit 0 ∧
      Ping.atSite r t=beat s p

variable {r : Nat → Row} {n t u k i : Nat} {s : Bool}

theorem naturalLane (h : Alto.Covered r n s) : Lane r n s (origin n) := by
  intro t l
  have p := armed h l
  exact ⟨p.1,Alto.fixed p 0 (by decide),Alto.fixed p 2 (by decide)⟩

theorem changedLane (h : Alto.Covered r n true) (k : Nat) (e : Bool) :
    Lane (cut r (day n k) e) n false (day n k+4) := fun _ l => quiet h k e l

def second (s : Bool) (p : Nat) (a : Bool) :=
  if a then (Mast.fixed s p).testBit 0 else Mast.west p 7

theorem table (s : Bool) : ∀i : Fin 3,
    let p := 12+5*i.val
    let a := Trill.first (!s) i.val
    let b := Trill.second i.val
    beat s (p%14)=a ∧ second s ((p+delay a)%14) a=b ∧
    Mast.west ((p+delay a)%14) 5=(a&&b) := by
  cases s <;> decide +kernel

theorem readAt (h : Timed r n) (q : Lane r n s u) (j : Nat) (l : u≤Alto.stamp n j) :
    Read r (Alto.stamp n j) (Trill.first (!s) (j%3)) (Trill.second (j%3)) := by
  let a := Trill.first (!s) (j%3)
  let t := Alto.stamp n j
  have g := table s ⟨j%3,by omega⟩
  dsimp only at g
  have p (d : Nat) : clock n (t+d)=(12+5*(j%3)+d)%14 := by
    unfold clock Alto.phase t Alto.stamp origin Alto.window period;omega
  have v := q t l
  have f := q (t+delay a) (Nat.le_trans l (Nat.le_add_right _ _))
  dsimp only at v f
  rw [show clock n t=(12+5*(j%3))%14 from p 0] at v
  rw [p] at f
  refine ⟨(h.shot _).mpr ⟨_,rfl⟩,v.2.2.trans g.1,?_,(f.1 5).trans g.2.2⟩
  change r (t+delay a) (operand a)=_
  refine Eq.trans ?_ g.2.1
  change r (t+delay a) (operand a)=second s ((12+5*(j%3)+delay a)%14) a
  cases b : a <;> rw [b] at f
  · exact f.1 7
  exact f.2.1

theorem natural (h : Alto.Covered r n s) (j : Nat) :
    Read r (Alto.stamp n j) (Trill.first (!s) (j%3)) (Trill.second (j%3)) :=
  readAt (normal h) (naturalLane h) j (by unfold Alto.stamp;omega)

theorem changed (h : Alto.Covered r n true) (k : Nat) (e : Bool) (l : 3*k+1<i) :
    Read (cut r (day n k) e) (Alto.stamp n i)
      (Trill.first true (i%3)) (Trill.second (i%3)) :=
  readAt (recover h k e) (changedLane h k e) i (by rw [date];unfold Alto.stamp;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
