import Rule30.TrackChimeVaneSeed

namespace Rule30.TrackChime.Vane
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code span)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 2500000
open Rule30.Plan.Packed (join)

/-! The literal 10 header, five padding zeros, delimiter, then 10b.
The final two prefix cells of the signal are the first two input cells.
At site 4033 only the third input digit changes. -/

def strip : Nat := 0x4e2936dad50dd7cffddb9c8c141f8fe73ac66abdf05f4fbf8410fdd79a90510f6d22a83e5a8290f7c5e8ca51c7a78b34ec0e5ea0a566de7960b61e901566778aeb13e5ff8ad6fa7a6af0e5c5386ab1f7fb12829c6070cda41fea936d8eeade31f87b89d3dde104442fd18a039e4eeb9e076f7699f74126a5c01f01f3926c83f2d9a278cc93776ac2a71bfa62c004e913f3fa1b0e2dea260a16da678064260d5f7d731fc25673bc128a1ed16c3ed3df5d881c0fd13164fd2050e097ea6f513adf44c8970487309f0083388654fa1914ecacc8fc61436ea79d2ad72649b8b19d7ea8c3adc645b9c6ac03ea315abfc0d4e9866bad53a8fd9e7738a61aecd3f01603fa1f3ac08e534a011c3b64816dc3896ed0548b37957f8c48f51e8dbb925e496c5bdcb1c292e4a0258c1b9f4126b42afd1a22981d28bab1f838b1a80ba40759439b72ae210bf99a78f360ab9dd39e2f956c3d711bdf7a828d94a9a083a80400cccc1a71a55078e06694414ddec7b0544dba1ba4162713b45fe85b22a46a4253875bb0ba9ec459dc52cb6555911e9652d2a0e4ce391aac4105f64305acb532489aea1de2170cb82587aa1e7d263d0806953fc5d735017a0557ed585727310183d990c6caad09c0c95bbb9e5d39bb6483a24f10ba7315755632987d15fcb1ffcfb578c4cc97f70db9669d4f1632c4d4267cace8ef4402c7b0

def lead (b : Bool) := 385+1024*b.toNat
def patch (b : Bool) := join 1 4023 strip (lead b)
def flight (x : Row) (b : Bool) := Has x 0 14013 (patch b)
def answer (b : Bool) := if b then 10 else 22

variable {x y : Row} {b : Bool}

theorem register (f : flight x b) : Has x 0 (Holly.Home.Sixteen.span 5) (code 5) := by
  apply f.replace (by decide)
  cases b <;> decide +kernel

theorem launch (f : flight x b) : Has x 4029 5 (Courier.word b) := by
  have e (p : Bool) : ∀i : Fin 5,(Courier.word p).testBit i.val=
      (patch p).testBit (4029+i.val) := by decide +revert +kernel
  intro k l
  rw [e b ⟨k,l⟩,f _ (by omega)]
  simp

set_option maxRecDepth 100000
set_option maxHeartbeats 250000000

private theorem falseCase : Packet.agree 5 (probe (patch false)) 22=true := by decide +kernel
private theorem trueCase : Packet.agree 5 (probe (patch true)) 10=true := by decide +kernel

theorem arrival (g : Ready x (Octet.issue y) 5) (f : flight x b) :
    Has (Octet.port x) 0 5 (answer b) := by
  apply (atProbe g (show Has x 0 14013 (patch b) from f)).replace (by decide)
  cases b
  · exact falseCase
  exact trueCase

theorem sample (g : Ready x (Octet.issue y) 5) (f : flight x b) :
    Octet.sample x=(!b) := by
  have a := arrival g f
  change Eye.logic (Octet.port x (0+↑(2:Nat))) (Octet.port x (0+↑(3:Nat)))
    (Octet.port x (0+↑(4:Nat)))=(!b)
  rw [←a 2 (by decide),←a 3 (by decide),←a 4 (by decide)]
  cases b <;> decide

end Rule30.TrackChime.Vane
