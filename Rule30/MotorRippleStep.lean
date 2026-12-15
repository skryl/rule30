import Rule30.MotorRippleFrame

/-! During each step, the same cells are rewritten several times.
The carrier bit appears at two additional sites and in both polarities. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Ripple
open Packet (Has evolve)
open Plan.Packed (join)

def cycle (f : Nat → Int → Bool) (b : Bool) : Prop :=
  f 0 (-2)=false ∧ f 0 (-1)=false ∧ f 0 0=b ∧ f 0 1=true ∧
  f 1 (-1)=b ∧ f 1 0=true ∧ f 1 1=(!b) ∧
  f 2 (-1)=false ∧ f 2 0=(!b) ∧ f 2 1=b ∧
  f 3 (-1)=b ∧ f 3 0=true ∧
  f 4 (-1)=false ∧ f 4 0=(!b) ∧ f 4 1=false ∧
  f 5 (-1)=b ∧ f 5 0=(!b) ∧
  f 6 (-1)=false ∧ f 6 0=true ∧ f 6 1=b ∧
  f 7 0=true ∧ f 8 0=true ∧ f 8 1=b

def visit (x : Row) (d : Int) (b : Bool) :=
  cycle (fun t j => run x t (d+j)) b

private def raw (w t : Nat) (j : Int) :=
  (evolve w t).testBit (20+j-↑t).toNat

set_option maxHeartbeats 5000000 in
private theorem check : ∀ u : Fin (2^8), cycle (raw (join 1 22 code u.val)) false := by
  unfold cycle
  decide +kernel

private theorem highCheck : cycle (raw bed) true := by unfold cycle;decide +kernel

variable {x y : Row} {d : Int} {w : Nat} {b : Bool}

private theorem read (h : Has x (d-20) 30 w) (p : cycle (raw w) b) :
    visit x d b := by
  have val (t : Nat) (i : Int) (a : t≤8) (lo : -2≤i) (hi : i≤1) :
      raw w t i=run x t (d+i) := by
    have e := (h.after t (m:=30-2*t) (by omega)) (20+i-↑t).toNat (by omega)
    rwa [show d-20+↑t+↑(20+i-↑t).toNat=d+i by omega] at e
  unfold cycle at p
  unfold visit cycle
  simpa (disch:=decide) only [val] using p

theorem Lead.visit (l : Lead y x d) (g : Guard y d) :
    visit x d false := by
  obtain ⟨u,h⟩ := expand (n:=8) (l.prefix g)
  exact read h (check u)

theorem Guard.visit (g : Guard y d) : visit y d true :=
  read (fun i hi => g i (by omega)) highCheck

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Ripple
