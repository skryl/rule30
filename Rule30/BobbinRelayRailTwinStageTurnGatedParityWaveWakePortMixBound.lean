import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixBit

/-!
A conservative common recurrence bound for the three possible output sites.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def width (p : Nat) : Nat → Nat
  | 0 => 2*p
  | k+1 => 2*width p k

variable {x : Row} {o d : Int} {t p : Nat}

theorem positive (l : 0<p) (k : Nat) : 0<width p k := by
  induction k with
  | zero => rw [width];omega
  | succ k ih => rw [width];omega

theorem pair (h : Toggle x o d t p) (l : 0<p) (k : Nat) :
    let s := Nor.prime t p+width p k
    Regular x o (d+↑k+1) s (width p k) ∧ Regular x o (d+↑k+2) s (width p k) := by
  induction k with
  | zero =>
    simp only [show (↑(0:Nat):Int)=0 from rfl,Int.add_zero,width]
    constructor
    · intro u v
      unfold Nor.prime at v
      rw [Write.Face.high h (by omega),Write.Face.high h (by omega)]
    intro u v
    exact Nor.repeats (Nor.mirror h) u (by omega)
  | succ k ih =>
    dsimp only at ih ⊢
    rw [width,show d+↑(k+1 : Nat)+1=d+↑k+2 by omega,
      show d+↑(k+1 : Nat)+2=d+↑k+3 by omega]
    refine ⟨delay (regularTwice ih.2) (by omega),?_⟩
    let a := d+↑k+3
    have w : Regular x o (a-2) (Nor.prime t p+width p k) (width p k) := by
      rw [show a-2=d+↑k+1 by unfold a;omega]
      exact ih.1
    have v : Regular x o (a-1) (Nor.prime t p+width p k) (width p k) := by
      rw [show a-1=d+↑k+2 by unfold a;omega]
      exact ih.2
    rw [show Nor.prime t p+2*width p k=Nor.prime t p+width p k+width p k by omega]
    rcases two w v (positive l k) with e|e
    · exact regularTwice e
    exact restored e

theorem periodic (h : Toggle x o d t p) (l : 0<p) {j : Nat} (w : Which j) :
    Regular x o (d+↑j) (Nor.prime t p+2048*p) (2048*p) := by
  rcases w with rfl|rfl|rfl
  · have e := multiple (pair h l 1).2 512
    simp only [width] at e
    rw [show 2*(2*p)*512=2048*p by omega] at e
    rw [show d+↑(3:Nat)=d+↑(1:Nat)+2 by omega]
    exact delay e (by omega)
  · have e := multiple (pair h l 5).2 32
    simp only [width] at e
    rw [show 2*(2*(2*(2*(2*(2*p)))))*32=2048*p by omega] at e
    rw [show d+↑(7:Nat)=d+↑(5:Nat)+2 by omega]
    exact delay e (by omega)
  have e := (pair h l 10).2
  rw [show width p 10=2048*p by simp only [width];omega] at e
  rw [show d+↑(12:Nat)=d+↑(10:Nat)+2 by omega]
  exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
