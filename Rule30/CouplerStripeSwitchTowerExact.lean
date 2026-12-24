import Rule30.CouplerStripeSwitchTowerControl
import Rule30.CouplerStripeQuartetSignalResult

/-! The written answer and the sequence of keep-or-overwrite
decisions have the same least period as the commands. This applies
even to the sequence of changes in the answers. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (target setupTime reg delta)
open Quartet.Signal (echo ranked)

variable {x : Row} {i : Int} {n : Nat}

theorem Live.reaches (h : Live x i) (n : Nat) : i≤pos x i n := by
  have v := (h.clock.atRank n).2.1
  unfold pos
  omega

theorem Live.exact (h : Live x i) (l : 0<n) (d a : Nat) (v : Bool)
    (e : ∀u,a≤u → (target x (pos x i n) (u+d) ^^ target x (pos x i n) u)=v) :
    2*span n∣d := by
  have f := h.engine l
  let m := a + ready x i n + setupTime (span n)
  have p := echo Quartet.Signal.checked ranked f f (m:=m) (s:=d) (t:=0)
    (by unfold m;omega) (by unfold m;omega) v (fun u g => by
      unfold reg
      rw [Nat.add_comm d,Nat.zero_add]
      exact e u (by unfold m at g;omega))
  apply sourceLeast f.source h.seed (Int.le_trans h.place (h.reaches _)) d m
  intro u g
  have z := p.1 u g
  rwa [Nat.add_comm d,Nat.zero_add] at z

theorem Live.changes (h : Live x i) (l : 0<n) (d a : Nat)
    (e : ∀u,a≤u → delta (reg x (pos x i n) 0) (u+d)=delta (reg x (pos x i n) 0) u) :
    2*span n ∣ d := by
  let f := reg x (pos x i n) 0
  apply h.exact l d a (f (a+d) ^^ f a)
  intro u g
  induction g with
  | refl => simp [f,reg]
  | @step u b ih =>
    have z := e u b
    unfold delta reg at z
    simp only [Nat.zero_add] at z
    rw [show u+1+d=u+d+1 by omega]
    exact (show ∀a b c d v : Bool,(a ^^ b)=(c ^^ d) → (a ^^ c)=v → (b ^^ d)=v by
      decide) _ _ _ _ _ z ih

end Rule30.WriteChain.Switch.Tower
