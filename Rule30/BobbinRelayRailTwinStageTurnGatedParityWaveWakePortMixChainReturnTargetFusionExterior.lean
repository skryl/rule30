import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionFrame

/-!
Translate the complete seed once to restore the same absolute exterior for every control word and input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def biasAt (o d : Int) (t : Nat) := o+d-6+12*↑t

def place (x : Row) (o d : Int) (t : Nat) := Transit.West.shift x (biasAt o d t)

def Exterior (x : Row) (t : Nat) :=
  (∀i : Int,i≤-48*↑t → x i=EpochFork.stock i) ∧
  ∃k : Nat,∀i : Int,↑k<i → x i=false

variable {x : Row} {o d : Int} {s t : Nat}

theorem placed (x : Row) (o d : Int) (t i : Nat) :
    rail (place x o d t) (o-biasAt o d t) i=rail x o i := by
  funext j
  have e := congrFun (Transit.West.shift_ray x (biasAt o d t) i) (o-biasAt o d t+j)
  rw [Carrier.ray,Transit.West.shift,Carrier.ray,
    show o-biasAt o d t+j-↑i=o-biasAt o d t-↑i+j by omega,
    show o-biasAt o d t+j+biasAt o d t-↑i=o-↑i+j by omega] at e
  exact e

theorem turn (t : Nat) (j : Int) :
    Carrier.ray EpochFork.stock t j=EpochFork.stock (j+12*↑t) := by
  have f : ∀i : Fin 3,∀k : Fin 36, EpochFork.wind i.val k.val =
      EpochFork.stock (↑k.val+12*↑i.val) := by decide +kernel
  have g := f (EpochFork.pos t) ⟨(j%36).toNat,by omega⟩
  rw [EpochFork.run,EpochFork.wind,EpochFork.stock,EpochFork.wind]
  simp only [EpochFork.wind,EpochFork.stock] at g
  rw [show EpochFork.pos (EpochFork.pos t).val=EpochFork.pos t by
        apply Fin.ext;simp only [EpochFork.pos];omega,
      show (↑(j%36).toNat:Int)%36=j%36 by omega,
      show (↑(j%36).toNat+12*↑(EpochFork.pos t).val:Int)%36=(j+12*↑t)%36 by
        simp only [EpochFork.pos];omega] at g
  exact g

theorem fixedWest (p : wall x o d t) (i : Int) (l : i≤-48*↑t) :
    place x o d t i=EpochFork.stock i := by
  let y := Transit.West.shift x (o+d-6)
  have u : EpochFork.Tail (Carrier.ray y t) 0 0 := by
    intro k _
    rw [Transit.West.shift_ray,EpochFork.edge,Transit.Wake.start]
    by_cases g : k=0
    · subst k
      exact (p.known 0 (by decide)).trans (by decide)
    exact p.west _ (by omega)
  let s := (3-t%3)%3
  have e : EpochFork.Tail (Carrier.ray y t) 0 (s+t) := by
    intro k r
    obtain ⟨n,g⟩ := Nat.dvd_of_mod_eq_zero (show (s+t)%3=0 by unfold s;omega)
    rw [EpochFork.edge,g,show 3*n=0+3*n by omega,EpochFork.period]
    exact u k r
  have h := EpochFork.recover t e
  let m := (-(i+12*↑t)).toNat
  have g := h m (by unfold m;omega)
  rw [EpochFork.edge,turn] at g
  change x (i+biasAt o d t)=_
  unfold y Transit.West.shift at g
  rw [show i+biasAt o d t= -↑m+(o+d-6) by unfold biasAt m;omega,g,
    EpochFork.stock,EpochFork.wind,
    show (-↑m+12*↑s:Int)%36=i%36 by unfold m s;omega]
  rfl

theorem exterior (p : wall x o d t)
    (r : ∃k : Nat,∀i : Int,↑k<i → x i=false) : Exterior (place x o d t) t := by
  obtain ⟨k,h⟩ := r
  refine ⟨fixedWest p,⟨k+(-biasAt o d t).toNat,?_⟩⟩
  intro i l
  exact h _ (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
