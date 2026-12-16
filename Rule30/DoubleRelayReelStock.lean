import Rule30.DoubleRelayReelCatch
import Rule30.PacketSpatial

/-!
Fixed western supplies for a recurrent command block. The common
half-line is computable by finite truncations and eventually periodic
when the same block physically recreates it.
-/
namespace Rule30.DoubleRelay.Reel
open Packet Routing Routing.Op Diagonal.Packets.Spatial
set_option Elab.async false

structure Stock where
  n : Nat
  pos : 0<n
  make : Row → Row
  keep : ∀ {x y : Row} {k : Nat}, Pins x k y → Pins (make x) (n+k) (make y)

namespace Stock

def build (d : Stock) : Nat → Row
  | 0 => fun _ => false
  | n+1 => d.make (d.build n)

def tape (d : Stock) : Row := fun j => d.build ((-j).toNat/d.n+1) j

variable {m n t : Nat} {x y : Row} {d : Stock}

private theorem close (d : Stock) (h : m≤n) : Pins (d.build m) (d.n*m) (d.build n) := by
  induction m generalizing n with
  | zero => intro j lo hi;simp at lo;omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.mul_succ,Nat.add_comm (d.n*m) d.n]
      exact d.keep (ih (by omega : m≤n))

private theorem cover (d : Stock) (j : Nat) : j<d.n*(j/d.n+1) := by
  rw [Nat.mul_succ]
  have h := Nat.mod_add_div j d.n
  have l := Nat.mod_lt j d.pos
  omega

theorem pins (d : Stock) (n : Nat) : Pins (d.build n) (d.n*n) d.tape := by
  intro j lo hi
  rcases Nat.le_total n ((-j).toNat/d.n+1) with h|h
  · exact d.close h j lo hi
  · have b := d.cover (-j).toNat
    exact (d.close h j (by omega) hi).symm

theorem fixed (d : Stock) : LeftEq d.tape (d.make d.tape) := by
  intro j hi
  let k := (-j).toNat/d.n
  have b : (-j).toNat<d.n*(k+1) := d.cover _
  have e := d.pins (k+1) j (by omega) hi
  rw [Nat.mul_succ] at b
  exact e.symm.trans (d.keep (d.pins k) j (by omega) hi)

theorem period (d : Stock) (l : d.n≤2*t) (z : LeftEq x d.tape)
    (u : LeftEq (fun i => run x t (i+t-d.n)) d.tape) :
    Repeats x (-1-d.n) (2^(2*t)) := by
  apply Determined.repeats
  apply determines (s:=0) d.pos (by omega)
  intro i hi
  have e := (u.trans z.symm) (i+d.n) (by omega)
  dsimp only at e
  rw [show i+d.n+t-d.n=i+t by omega] at e
  simpa [Diagonal.Packets.Ground.right,run] using e

end Stock

/-- A fixed number of physical ticks and a fixed westward shift. -/
def visit (time stride : Nat) (x : Row) (k : Nat) : Row := fun j =>
  run x (time*k) (j-stride*(k:Int))

theorem visit_zero (t d : Nat) (x : Row) : visit t d x 0=x := by
  funext j;simp [visit,run]

theorem visit_add (t d : Nat) (x : Row) (k m : Nat) :
    visit t d x (k+m)=visit t d (visit t d x k) m := by
  funext j
  unfold visit
  rw [Nat.mul_add,run_add,Recurrent.translate]
  congr 1
  rw [Int.natCast_add,Int.mul_add]
  omega

theorem view (t d : Nat) (x : Row) (k e : Nat) (j : Int) :
    run (visit t d x k) e j=run x (t*k+e) (j-d*(k:Int)) := by
  unfold visit
  rw [Recurrent.translate,run_add]

end Rule30.DoubleRelay.Reel
