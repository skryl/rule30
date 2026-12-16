import Rule30.PentaTollEyeLatchCone3
import Rule30.PentaTollEyeLatchReceipts

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

def case0 : Record :=
  ⟨start0, launch0, panel0, pick0, half0, leave0, edge0, gate0, finish0, changed0, other0, edit0⟩

theorem case0Valid : Runs case0 :=
  ⟨launch0_certified,panel0_certified,pick0_certified,half0_certified,
    leave0_certified,edge0_certified,gate0_certified,finish0_certified,
    changed0_certified,other0_certified,edit0Eq⟩

theorem case0Check : receipt case0 false false := by
  unfold receipt
  decide +kernel

def case1 : Record :=
  ⟨start1, launch1, panel1, pick1, half1, leave1, edge1, gate1, finish1, changed1, other1, edit1⟩

theorem case1Valid : Runs case1 :=
  ⟨launch1_certified,panel1_certified,pick1_certified,half1_certified,
    leave1_certified,edge1_certified,gate1_certified,finish1_certified,
    changed1_certified,other1_certified,edit1Eq⟩

theorem case1Check : receipt case1 false true := by
  unfold receipt
  decide +kernel

def case2 : Record :=
  ⟨start2, launch2, panel2, pick2, half2, leave2, edge2, gate2, finish2, changed2, other2, edit2⟩

theorem case2Valid : Runs case2 :=
  ⟨launch2_certified,panel2_certified,pick2_certified,half2_certified,
    leave2_certified,edge2_certified,gate2_certified,finish2_certified,
    changed2_certified,other2_certified,edit2Eq⟩

theorem case2Check : receipt case2 true false := by
  unfold receipt
  decide +kernel

def case3 : Record :=
  ⟨start3, launch3, panel3, pick3, half3, leave3, edge3, gate3, finish3, changed3, other3, edit3⟩

theorem case3Valid : Runs case3 :=
  ⟨launch3_certified,panel3_certified,pick3_certified,half3_certified,
    leave3_certified,edge3_certified,gate3_certified,finish3_certified,
    changed3_certified,other3_certified,edit3Eq⟩

theorem case3Check : receipt case3 true true := by
  unfold receipt
  decide +kernel


end Rule30.Penta.Toll.EyeLatch
