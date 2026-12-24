import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortJoin

/-!
All compiled inputs retain the same absolute western phase and blank east.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {o z d : Int} {N i j s t T : Nat}

theorem inherited (h : Drifted x o T) (l : T≤s) (m : s%4=t%4)
    (a : Agrees y x z o t s d) (w : 1≤d) :
    Drifted y z t := by
  have v := drifted h l
  have e : band t=band s := by rw [Wave.phase t,←m,←Wave.phase s]
  refine ⟨?_,?_⟩
  · funext q
    rw [west,a _ (by omega),e]
    exact congrFun v.1 q
  rw [a _ w,e]
  exact v.2

theorem western (h : Drifted x (origin N) t) (l : t≤release N) :
    ∀q≥48*release N, x (-908-↑q)=band 0 (q+20) := by
  intro q u
  have b := retreat (j:=0) (x:=x) (o:=origin N)
    (t:=t) (fun i _ => congrFun h.1 i) (q+2*release N) (by omega)
  rw [show origin N-↑(q+2*release N : Nat)= -908-↑q by unfold origin;omega] at b
  rw [b]
  apply rotation
  unfold release Bank.start base bias
  omega

theorem eastern (x : Row) (o : Int) (s D N i j : Nat) (c : Bool) (r : Nat) :
    ∀z : Int,↑(depth N i j+413+D : Nat)<z → matchAt x o s D N i j c r z=false := by
  intro z h
  apply blank
  unfold skip
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
