import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnPad

/-!
One ordinary launch carries the complete program and then the infinite stored bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def reconnect (X : Seeds) (x : Row) (z o d : Int) (s m U : Nat) : Seeds :=
  fun j v => restart (X j v) x z o d (endAt s m U) U

def Continues (Y : Seeds) (x : Row) (z o : Int) (s U T n : Nat) (f : Plan) (m : Nat) :=
  Computes Y z (address x o T n) s f m ∧
    ∀j v,Stored (Y j v) x (z+3) o (endAt s m U) U T n (result (j && v) f m)

variable {X : Seeds} {x : Row} {z o d : Int} {s U T n m : Nat} {f : Plan}

theorem original (a : Computes X z d s (pad f m) (total s m U)) (x : Row) (o : Int) :
    Computes (reconnect X x z o d s m U) z d s f m := by
  intro j v k l
  rw [reconnect,blockKept _ _ _ _ _ _ (before l),
    a _ _ _ (Nat.le_trans l (bound s m U).1),padded,show min k m=k by omega]

theorem resume (h : Drifted x o T) (q : Landing x o T n U)
    (a : Computes X z (address x o T n) s (pad f m) (total s m U)) :
    Continues (reconnect X x z o (address x o T n) s m U) x z o s U T n f m := by
  refine ⟨original a x o,?_⟩
  intro j v
  apply returned h q (bound s m U).2.2
  have r := a j v _ (Nat.le_refl _)
  have l := (bound s m U).1
  rw [padded,show min (total s m U) m=m by omega] at r
  exact r

theorem uniform {t : Nat} (a : Zone X z d t s) (x : Row) (o : Int) (m U : Nat)
    (v : Bool) (i : Int) (l : i<intercept z d (endAt s m U)) :
    reconnect X x z o d s m U false v i=reconnect X x z o d s m U true v i := by
  have g : s≤endAt s m U := Nat.le_add_right _ _
  exact commonWest (periphery (a v) g) (fun _ _ => rfl) i l

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
