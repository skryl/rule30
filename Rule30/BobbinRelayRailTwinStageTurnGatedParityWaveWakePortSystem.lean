import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortProgram

/-!
Common hardware and date for every word and every legal live debit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- What holds of the actual compiled row, including its two absolute
tails, initial gate and the unbounded family of generated stations. -/
def Installed (y x : Row) (o : Int) (T n N r : Nat) (w : Tape) (i j : Nat) :=
  let z := origin N
  let t := date N r
  (∀q≥48*release N,y (-908-↑q)=band 0 (q+20)) ∧
  (∀a : Int,↑(depth N i j+413+edge x o T n : Nat)<a → y a=false) ∧
  Contact y x z o t (visit x o T n N r w) T n (pulse i j) ∧
  Operates y x z o t T n N r w (pulse i j) ∧
  Follows y x z o t (warm x o T n N r) T n ∧
  (∀k≤n,address y z t k=address x o T k) ∧
  ∀k,Nor.Station y z t k

variable {x : Row} {o : Int} {T n N r i j : Nat}

theorem installed (h : Drifted x o T) (u : i≤N) (v : j≤N)
    (g : Rear.cost j≤i) (n r : Nat) (w : Tape) (c : Bool) :
    Installed (layout x o T n N r w i j c) x o T n N r w i j := by
  have a := loaded h u v g n r w c
  exact ⟨western a.1 (by unfold date;omega),
    eastern x o (visit x o T n N r w) (edge x o T n) N i j c r,
    a,operates h a,track h a,fun _ b => addresses h a.1 (current x o T n N r w).1 a.2.1 b,
    Nor.station a.1⟩

theorem build (h : Drifted x o T) (n N : Nat) :
    ∃r<4,(∀i<n,∀j<n,i≠j → Program x o T n N r i j) ∧
      ∀i≤N,∀j≤N,Rear.cost j≤i → ∀w c,
        Installed (layout x o T n N r w i j c) x o T n N r w i j := by
  obtain ⟨r,u,q⟩ := shared h n N
  exact ⟨r,u,q,fun _ l _ m g w c => installed h l m g n r w c⟩

theorem template (N : Nat) (c : Bool) :
    Drifted (launch N 0 0 c []) (origin N) (release N) :=
  (Wake.zero (N:=N) (i:=0) (j:=0) (by omega) (by omega) (by decide) c).mpr (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
