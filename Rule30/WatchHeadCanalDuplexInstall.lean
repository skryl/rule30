import Rule30.WatchHeadCanalDuplexPort

/-! Moving-frame installation changes only cells below the chosen
raw ray. Changing the incoming upper trajectory is permitted.
No flag inspection is part of this step. -/
namespace Rule30.Cable.Duplex
open Quick.Seven.Library.Steer.Back (repair restore)
open Ferry (Below)
open Dual.Guard (Pass)
open Ruler (frame)
set_option maxRecDepth 4500

def install (K t : Nat) (ps : Program) (x : Row) :=
  repair x t (point K t-1) (launch K t ps (run x t))

variable {K t : Nat} {ps : Program}

theorem installed (K t : Nat) (ps : Program) (x : Row) :
    run (install K t ps x) t=launch K t ps (run x t) ∧
    ∀v≤t,∀i>point K t-1-↑t+↑v,run (install K t ps x) v i=run x v i := by
  apply restore
  intro i l
  exact if_neg (by omega)

theorem trace (K t : Nat) (ps : Program) (x : Row) (v : Nat) (i : Int) (l : ray K≤i) :
    frame (install K t ps x) v i=frame x v i := by
  have a : ∀j≥ray K,install K t ps x j=x j :=
    fun j s => (installed K t ps x).2 0 (Nat.zero_le _) j (by unfold point;omega)
  exact Ruler.same a _ _ l

theorem lower (K t : Nat) (ps : Program) (x : Row) :
    Below (run (install K t ps x) t) (layout K t ps) (point K t) := by
  rw [(installed K t ps x).1]
  exact fun _ l => if_pos l

theorem result (x : Row) (h : t+ps.length=K) :
    Pass (T K) (install K t ps x) (T K) (frame x t (ray K) && valid ps) := by
  have z := transfer h (run x t)
  rw [←(installed K t ps x).1] at z
  unfold Pass at *
  rw [←run_add,timeline h] at z
  exact z

theorem calibrated (x : Row) (h : t+ps.length=K) :
    Oscillator.calibrated (install K t ps x) (T K) :=
  (result x h).1

end Rule30.Cable.Duplex
