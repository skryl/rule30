import Rule30.DoubleRelayBobbinTrackPostSeamTrace
import Rule30.ForwardTrace

/-! The six high-address cells immediately beyond the shared
launch stock. Both states follow the same rules up to the short
receiver. Compare its panel directly with the longer lane. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 1200000
open TagRelay TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Ready Nibble)
open Rotor.Front.Pair.Compass (stock)
open Ruler (frame)
set_option maxRecDepth 5000

def short (k : Nat) := reader.calm.testBit (1653+k)
def long (k : Nat) := stock (90+14690) (-13615+↑k)

theorem six : ∀i : Fin 6, short i.val ≠ long i.val ↔ i.val=0 := by
  decide +kernel

variable {x y z : Row} {v : Bool}

theorem close (g : Ready x (route reader 1319 y) (Gate.branch v))
    (k : Nat) (l : k<6) : frame (Apex.start x) 14690 (-13615+↑k)=short k := by
  have a := (launch (y:=reader.arm plan west 1319 y) g).1
  have f := Receiver.install (routed g (by decide)).sent a (by decide) (1653+↑k)
    (by change 1653+(k:Int)<↑(1661:Nat)-2;omega)
  rw [Transit.Plan.port,view,Receiver.panel,if_neg (by omega)] at f
  change frame (Apex.start x) 14690 (-13607-↑(1661:Nat)+(1653+↑k))=
    reader.calm.testBit (1653+↑k:Int).toNat at f
  rwa [show (-13607:Int)-↑(1661:Nat)+(1653+↑k) = -13615+↑k by omega,
    show (1653+↑k:Int).toNat=1653+k by omega] at f

theorem farLane (g : Ready x (route reader 1464 y) (Gate.branch v))
    (k : Nat) (l : k<6) : frame (Apex.start x) 14690 (-13615+↑k)=long k := by
  have c := routed g (by decide)
  have w : Corridor (Apex.start x) 1320 (Gate.branch v) :=
    ⟨by decide,fun _ u h => c.2.1 _ (Int.le_trans (by decide) u) h,c.2.2⟩
  exact w.sent.early (by change 14690<14700+_;omega)
    (by change -13616-2≤ -13615+(k:Int);omega)
    (by cases v
        · change -13615+(k:Int)< -13616+2*↑(12:Nat);omega
        · change -13615+(k:Int)< -13616+2*↑(10:Nat);omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
