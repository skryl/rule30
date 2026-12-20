import Rule30.BobbinRelayRailTwinStageLatchPositive5

/-! The complete trailer and the released pulse count are checked at each cut. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

def pathPositive : Route := (PositivePart0++(PositivePart1++(PositivePart2++(PositivePart3++(PositivePart4++(PositivePart5++(PositivePart6++(PositivePart7++(PositivePart8++(PositivePart9++(PositivePart10++(PositivePart11++(PositivePart12++(PositivePart13++(PositivePart14++(PositivePart15++(PositivePart16++(PositivePart17++(PositivePart18++(PositivePart19++(PositivePart20++(PositivePart21++(PositivePart22++(PositivePart23++(PositivePart24++(PositivePart25++(PositivePart26++(PositivePart27++(PositivePart28++(PositivePart29++(PositivePart30++(PositivePart31++(PositivePart32++(PositivePart33++(PositivePart34++(PositivePart35++(PositivePart36++(PositivePart37++(PositivePart38++(PositivePart39++(PositivePart40++(PositivePart41++(PositivePart42++(PositivePart43++(PositivePart44++(PositivePart45++PositivePart46))))))))))))))))))))))))))))))))))))))))))))))

theorem checkedPositive : accepts pulse active pathPositive Stage.bits pulse active=true :=
  (compose PositivePart0_ok
    (compose PositivePart1_ok
    (compose PositivePart2_ok
    (compose PositivePart3_ok
    (compose PositivePart4_ok
    (compose PositivePart5_ok
    (compose PositivePart6_ok
    (compose PositivePart7_ok
    (compose PositivePart8_ok
    (compose PositivePart9_ok
    (compose PositivePart10_ok
    (compose PositivePart11_ok
    (compose PositivePart12_ok
    (compose PositivePart13_ok
    (compose PositivePart14_ok
    (compose PositivePart15_ok
    (compose PositivePart16_ok
    (compose PositivePart17_ok
    (compose PositivePart18_ok
    (compose PositivePart19_ok
    (compose PositivePart20_ok
    (compose PositivePart21_ok
    (compose PositivePart22_ok
    (compose PositivePart23_ok
    (compose PositivePart24_ok
    (compose PositivePart25_ok
    (compose PositivePart26_ok
    (compose PositivePart27_ok
    (compose PositivePart28_ok
    (compose PositivePart29_ok
    (compose PositivePart30_ok
    (compose PositivePart31_ok
    (compose PositivePart32_ok
    (compose PositivePart33_ok
    (compose PositivePart34_ok
    (compose PositivePart35_ok
    (compose PositivePart36_ok
    (compose PositivePart37_ok
    (compose PositivePart38_ok
    (compose PositivePart39_ok
    (compose PositivePart40_ok
    (compose PositivePart41_ok
    (compose PositivePart42_ok
    (compose PositivePart43_ok
    (compose PositivePart44_ok
    (compose PositivePart45_ok
    PositivePart46_ok))))))))))))))))))))))))))))))))))))))))))))))

theorem passPositive {x : Tape} {n j : Nat} (h : At x n (train pulse active j))
    (w : Window x n 2932 Stage.bits.testBit) :
    At x (n+2932) (train pulse active (j+22)) := verified checkedPositive h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
