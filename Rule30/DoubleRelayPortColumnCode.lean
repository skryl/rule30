import Rule30.DoubleRelayPort
import Rule30.DoubleTapePentColumnPrefix

/-! The full initial column for each of the three cycling commands. The
kernel also checks the first ten bits and all early window starts. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Column
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open PeriodTest
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option maxHeartbeats 26000000

def seed (a : Phase) : Nat :=
  [0x6c62978613dafeadfde6d724326d89ce3329da913d3400ca836bdf8900996a6fd7cb7e9b247e8cb86e91b2c0a38187c3ffae6bd22d0772ac7fd9d6554bd76d14bb92df3886d1fd25af7fddcb2e80043b5dadade12fa23507527a178a1727d72ffe2a55a8e24057573f4399b8be83025e5be9a82110bd0777c39c293cc30925a63fa8e7b67f5e44f47386670dcd798d1db578af785a8ee07e891aaed1aeb8db95968ad0fbe605be1dfe1f8c506e6312f2e4dc4c0aa15cce8dac784fc64197b4b4ed2012bcec8e75784866789487bbd,
   0x6c62978613dafeadfde6d724326d89ce3329da913d3400ca836bdf8900996a6fd7cb7e9b247e8cb86e91b2c0a38187c3ffae6bd22d0772ac7fd9d6554bd76d14bb92df3886d1fd25af7fddcb2e80043b5dadade12fa23507527a178a1727d72ffe2a55a8e24057573f4399a8d5087553d3134c19a9ca4d451b2d40373aef0afdfaf9a096c7d7f7d15be11caa0fbac745f51e4eb6ff345cb7fd2e8f10cf4eb356f12da4e1e9484367594a756fb56af1cad68d4671e17977c9b8b4be69db45b02b14575328c11b86ce4ef6f3ba267a3,
   0x6c62978613dafeadfde6d724326d89ce3329da913d3400ca836bdf8900996a6fd7cb7e9b247e8cb86e91b2c0a38187c3ffae6bd22d0772ac7fd9d6554bd76d14bb92df3886d1fd25af7fddcb2e80043b5dadade12fa23507527a178a1727d72ffe2a55a8e240601fe0c21296a6a11d144e4267c19bfa6def3e7109d58b15aeb908e7ca1a5dc0453b154a5edef7790a360f8c0f07746fce347b06b26b7e1633d140657f4cce831c88c3ec6b40329f17ba6e310effdee8bb5495042646a0051b73e31425f3844752fac8b780820873f][a.val]!

def prefixBits (a : Phase) : Nat :=
  [0xa1a3403bdcd6700bd786d3afd8853fcd66c741178f8d5f1c49ef4a955cfc6f7c57282b49ed39ea31e68982eb3e95ead7d3a6f76012452afc555c9fa844b377306dff01b45c57c42a68289ffd85a9e486ad3de9e2789b35947dd543bf6231634f1f0e7baf7e1ac8032c19b100c938cf04da1b059f8e69c7b99a8fed2f42bf1369950c662dc67dae4af50a49,
   0xa1a3403bdcd6700bd786d3afd8853fcd66c741178f8d5f1c49ef4a955cfc6f7c57282b49ed39ea31e68982eb3e95ead7d3a6f76012452afc555c9fa844b377f29a5bc55cddebea7745bc0b3c674abb80957d4d19db4467b888925a4a11a781e0449dbbaf7e1ac8032c19b100c938cf04da1b059f8e69c7b99a8fed2f42bf1369950c662dc67dae4af50a49,
   0xa1a3403bdcd6700bd786d3afd8853fcd66c741178f8d5f1c49ef4a955cfc6f7c57282b49ed39ea31e68982eb3e95ead7d3a6f76012452afc555c9fa844b361359265a29eebc003d86d211f4bc0b7ab03a2f9741dd83a0286b8870039c75b12e860f47491369cb6e32c19b100c938cf04da1b059f8e69c7b99a8fed2f42bf1369950c662dc67dae4af50a49][a.val]!

def op (a : Phase) := table (action a)

private theorem verified (a : Phase) :
    Beat.verify 17 112722 (keys (op a)) (seed a)=true ∧
    Beat.trail (seed a) 1118 1118=prefixBits a := by
  decide +revert +kernel

private theorem first (a : Phase) (i : Fin 10) :
    (prefixBits a).testBit i.val=(585:Nat).testBit i.val := by decide +revert +kernel

private theorem before (a : Phase) (j : Fin 1118) :
    ¬∀ i : Fin 11,beginning (prefixBits a) (j.val+i.val)=(1962:Nat).testBit i.val := by
  decide +revert +kernel

theorem check (a : Phase) : Tested (op a) (prefixBits a) :=
  tested (by rw [op,table];exact Five.Device.cost_map _) (verified a).1 (verified a).2
    ⟨first a,before a⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Column
