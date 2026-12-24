import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortKeep

/-!
The first result is the generated control XOR the actual arithmetic bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def control (x : Row) (o : Int) (T n N r : Nat) (w : Tape) :=
  Write.control x o (address x o T n) (visit x o T n N r w)

def Operates (y x : Row) (z o : Int) (t T n N r : Nat) (w : Tape) (b : Bool) :=
  (∀i<n,read y z t t i=w i) ∧ read y z t t n=b ∧
    Write.Gate y z (address x o T n) t (control x o T n N r w) b ∧
    read y z t (t+1) n=(control x o T n N r w ^^ b)

variable {x y : Row} {o z : Int} {T n N r t : Nat} {b : Bool} {w : Tape}

theorem operates (h : Drifted x o T)
    (g : Contact y x z o t (visit x o T n N r w) T n b) :
    Operates y x z o t T n N r w b := by
  have u := state h g
  exact ⟨u.1,u.2,first h (current x o T n N r w).1 g⟩

theorem operatesOn (h : Drifted x o T) {i j : Nat} (u : i≤N) (v : j≤N)
    (g : Rear.cost j≤i) (n r : Nat) (w : Tape) (c : Bool) :
    Operates (layout x o T n N r w i j c) x (origin N) o (date N r)
      T n N r w (pulse i j) :=
  operates h (loaded h u v g n r w c)

theorem encode (h : Drifted x o T) {k : Nat} (v : k<2^n)
    (l : ∀i<n,Write.Table x o T (warm x o T n N r) k i=w i) :
    control x o T n N r w=Write.line x o T n (warm x o T n N r) k := by
  have y : since x o T n≤warm x o T n N r := by
    have a := Wire.since_le (x:=x) (o:=o) (T:=T) (n:=n+1) (Nat.le_succ n)
    unfold warm
    omega
  have z : index x o T (warm x o T n N r) w n=k :=
    Write.injective h y _ _ (index_lt _ _ _ _ _ _) v
      (fun i b => (word h n N r w i b).trans (l i b).symm)
  simp only [control,visit,z,Write.line,Write.samples]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
