import Rule30.QuickLibraryRoots

/-! A complete prefix and edge certificate for a 4-tick transport. -/
namespace Rule30.Quick.Seven.Library

def holdCmd := pulse 0x7 0x0
def hold := Wire.of 4 holdCmd

namespace Hold

private def rows : Bool → Bool → Nat → Bank
  | false, false, 0 => ⟨20,10,0xfd5dfdd5dfc55dfbd5df9d5df855df5d5df3d5df1d5df055df⟩
  | false, false, 1 => ⟨20,11,0xe5440cd440c5440a54408d440854406d44045440254400d44005440⟩
  | false, false, 2 => ⟨20,15,0xfd6e1ed6e1d56e1cd6e1bd6e1a56e1956e18d6e17d6e1756e16d6e13d6e1256e1156e10d6e1⟩
  | false, false, 3 => ⟨20,17,0xfd232f5232d5232c5232bd232b5232a523295232852327d23275232552324523235232252321523205232⟩
  | false, false, 4 => ⟨20,17,0xfdf5ff5f5fedf5fd5f5fcdf5fbdf5fb5f5f95f5f8df5f85f5f7df5f6df5f55f5f35f5f15f5f0df5f05f5f⟩
  | false, true, 0 => ⟨20,17,0xfdf5ff5f5fedf5fd5f5fcdf5fbdf5fb5f5f95f5f8df5f85f5f7df5f6df5f55f5f35f5f15f5f0df5f05f5f⟩
  | false, true, 1 => ⟨20,15,0xf4140d4140cc140b4140a4140941408c1408414074140541403414024140141400c14004140⟩
  | false, true, 2 => ⟨20,14,0xfe361f6361d6361ce361be361b6361963618e3617e361763615636136361163610e361⟩
  | false, true, 3 => ⟨20,10,0xf3532d3532b353293532835327353253532335321353203532⟩
  | false, true, 4 => ⟨20,10,0xfd5dfdd5dfc55dfbd5df9d5df855df5d5df3d5df1d5df055df⟩
  | true, false, 0 => ⟨27,10,0x3f577efeeaefdfc55dfbf7abbf7e7577efc2aefdf5d5dfbe7abbf7c7577ef82aefdf⟩
  | true, false, 1 => ⟨27,11,0x1ca8810335102062a2040a5440811a8810215102036a204045440804a8810035102002a2040⟩
  | true, false, 2 => ⟨27,15,0x1fadc387b5b870eab70e1cd6e1c37adc38695b870cab70e18d6e1c2fadc385d5b870b6b70e13d6e1c24adc38455b87086b70e1⟩
  | true, false, 3 => ⟨27,17,0x7e91932f523265aa464cb148c995e91932b5232654a464ca548c9942919327d23264ea464c9548c99229193235232644a464c8548c990291932⟩
  | true, false, 4 => ⟨27,17,0x7efafdff5f5fbfdbebf7f57d7efe6fafdfbdf5fbf6bebf7e57d7efc6fafdf85f5fbefbebf7db7d7efaafafdf35f5fbe2bebf7c37d7ef82fafdf⟩
  | true, true, 0 => ⟨27,17,0x7efafdff5f5fbfdbebf7f57d7efe6fafdfbdf5fbf6bebf7e57d7efc6fafdf85f5fbefbebf7db7d7efaafafdf35f5fbe2bebf7c37d7ef82fafdf⟩
  | true, true, 1 => ⟨27,15,0x1e828103505020660a040b4140814828102505020460a0408414080e8281015050201a0a04024140802828100305020020a040⟩
  | true, true, 2 => ⟨27,14,0x3f8d870fb1b0e1d6361c39c6c386f8d870db1b0e196361c31c6c385f8d870bb1b0e156361c26c6c38458d870871b0e1⟩
  | true, true, 3 => ⟨27,10,0x3cd4c9969a9932b35326526a64ca0d4c9939a9932535326466a64c84d4c9901a9932⟩
  | true, true, 4 => ⟨27,10,0x3f577efeeaefdfc55dfbf7abbf7e7577efc2aefdf5d5dfbe7abbf7c7577ef82aefdf⟩
  | _, _, _ => ⟨0,0,0⟩

private def signs : Bool → Bool → Nat → Nat
  | false, false, 0 => 0x1830810285142848906204030e08301
  | false, false, 1 => 0x1830a14204142860c162c10908347061004380
  | false, false, 2 => 0x4082850c18408183078f1c38008022410a1a10807160c481
  | false, false, 3 => 0x4082040a14387122458b1e3c60c001c109083428e1a10806140c401
  | false, true, 0 => 0x4081830a143060e1c4891c3868d1830007062828d1a145841208401
  | false, true, 1 => 0x81060c2040e1c489183058b1428087062c5831a144020e04300
  | false, true, 2 => 0x81060c2040a143061224408001408606204030e08301
  | false, true, 3 => 0x2041830a144890e1c08506204030c08200
  | true, false, 0 => 0x1830810285142848906204030e08301
  | true, false, 1 => 0x1830a14204142860c162c10908347061004380
  | true, false, 2 => 0x4082850c18408183078f1c38008022410a1a10807160c481
  | true, false, 3 => 0x4082040a14387122458b1e3c60c001c109083428e1a10806140c401
  | true, true, 0 => 0x4081830a143060e1c4891c3868d1830007062828d1a145841208401
  | true, true, 1 => 0x81060c2040e1c489183058b1428087062c5831a144020e04300
  | true, true, 2 => 0x81060c2040a143061224408001408606204030e08301
  | true, true, 3 => 0x2041830a144890e1c08506204030c08200
  | _, _, _ => 0

set_option maxRecDepth 9000
set_option maxHeartbeats 10000000

private theorem table : ∀ m v : Bool, ∀ i : Fin 4,
    Link (holdCmd i.val) (rows m v i.val) (rows m v (i.val+1)) (signs m v i.val) := by
  decide +kernel

theorem proof : ∀ m v, Sends hold (slot m v) (slot m (!v)) := by
  intro m v
  have a := verify (s:=rows m v) (key:=signs m v) (table m v)
  rw [show rows m v 0=slot m v by cases m <;> cases v <;> rfl,
    show rows m v 4=slot m (!v) by cases m <;> cases v <;> rfl] at a
  exact a

end Hold
end Rule30.Quick.Seven.Library
