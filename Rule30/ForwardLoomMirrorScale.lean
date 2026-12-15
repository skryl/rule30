import Rule30.ForwardLoomMirror
import Rule30.ForwardLoomScaleWest

/-! A common inverse strip over the idle pair puts an arbitrary
western continuation immediately beside the actual comparison bit.
The only varying input to the strip is the number of tests. -/
namespace Rule30.ForwardLoom.Mirror
open HiddenTile Weave
open Ruler (frame)

def cutoff (n : Nat) := 1697+7924*n
def clock (n : Nat) := 39+236*n
def entry (n : Nat) : Int := -↑(cutoff n)+(1293+10305*(n:Int))

def rewind (y : Row) (p : Nat) : Nat → Nat → Bool
  | 0 => fun i => y (-↑i-1)
  | u+1 => fun i => (Scale.ramp p (rewind y (p+1) u) (i+1)).1

def seed (y : Row) (vs : List Test) : Row := fun i =>
  let t := cutoff vs.length
  if i < -↑t then rewind y (clock vs.length) t (-↑t-1-i).toNat
  else place (fun _ => false) (entry vs.length) (blocks vs) i

def high (vs : List Test) := decide (vs.length<count vs)

theorem axes (vs : List Test) :
    entry vs.length-↑(width (blocks vs))= -↑(cutoff vs.length) ∧
    17+offset (blocks vs)=clock vs.length := by
  rw [entry,clock,(layout vs).1,(layout vs).2]
  omega

theorem ready (y : Row) (vs : List Test) :
    Loaded (seed y vs) (entry vs.length) (blocks vs) := by
  have g := loaded (fun _ => false) (entry vs.length) (blocks vs)
  have e := (axes vs).1
  constructor
  · apply Scale.congruent g.1
    intro i hi _
    rw [seed,if_neg (by omega)]
  intro i hi
  rw [seed,if_neg (by omega),g.2 _ hi]

theorem quiet (y : Row) (vs : List Test) {i : Int} (h : entry vs.length+957≤i) :
    seed y vs i=false := by
  have e := (axes vs).1
  rw [seed,if_neg (by omega),upper _ _ _ h]

theorem start (y : Row) (vs : List Test) : seed y vs (entry vs.length+957)=false :=
  quiet y vs (Int.le_refl _)

theorem early (y : Row) (vs : List Test) (h : vs.length≤count vs) {u : Nat}
    (l : u<cutoff vs.length) :
    Strip (frame (seed y vs) u) (-↑(cutoff vs.length)) 2 (pair (clock vs.length+u)) := by
  rw [←(axes vs).1,←(axes vs).2]
  apply (ready y vs).idle (start y vs)
  rw [(norm vs false).2]
  unfold cutoff at l
  omega

theorem read (y : Row) (vs : List Test) (h : vs.length≤count vs) :
    run (seed y vs) (cutoff vs.length) 0=high vs := by
  have g := (ready y vs).first (start y vs)
  rw [(norm vs false).2,(axes vs).1,(axes vs).2] at g
  have e (x : Row) (t : Nat) : frame x t (-↑t)=run x t 0 := by
    rw [frame,show -(t:Int)+t=0 by omega]
  rw [←e,high]
  by_cases l : vs.length<count vs
  · rw [decide_eq_true l,g.1 _ (by unfold cutoff;omega),pair,
      show (clock vs.length+cutoff vs.length)%34=2 by unfold clock cutoff;omega]
    exact (live false).2
  rw [decide_eq_false l]
  have z := g.2.1
  rw [show 1697+7890*vs.length+34*count vs=cutoff vs.length by unfold cutoff;omega] at z
  exact z

theorem trace (y : Row) (vs : List Test) (h : vs.length≤count vs)
    (t u : Nat) (eq : t+u=cutoff vs.length) :
    ∀ i : Nat, frame (seed y vs) t (-↑(cutoff vs.length)-↑i-1)=
      rewind y (clock vs.length+t) u i := by
  induction t generalizing u with
  | zero =>
    rw [Ruler.origin,Nat.add_zero,show u=cutoff vs.length by omega]
    intro i
    rw [seed,if_pos (by omega)]
    congr 1
    omega
  | succ t ih =>
    have z := ih (u+1) (by omega)
    rw [←Nat.add_assoc]
    exact Scale.recover (early y vs h (by omega)) (y:=rewind y (clock vs.length+t+1) u) z

theorem restore (y : Row) (vs : List Test) (h : vs.length≤count vs)
    (i : Int) (hi : i<0) :
    run (seed y vs) (cutoff vs.length) i=y i := by
  have z := trace y vs h (cutoff vs.length) 0 rfl (-i-1).toNat
  rw [frame,show -↑(cutoff vs.length)-↑(-i-1).toNat-1+↑(cutoff vs.length)=i by omega,
    rewind] at z
  dsimp only at z
  rw [show -↑(-i-1).toNat-1=i by omega] at z
  exact z

end Rule30.ForwardLoom.Mirror
