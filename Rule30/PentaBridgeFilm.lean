import Rule30.WatchRayHead

/-! A kernel certificate for a common western strip. The packed rule is
the actual right-moving Rule 30 map. No native decision procedure is used.
At each tick the two low bits agree until the last tick. At each of the
last d steps the center just west of the moving contact is low in BOTH
orbits. The final leftmost values are opposite. -/
namespace Rule30.Penta.Bridge
open Watched.Control.Motion.Vault (Ray.hop Ray.walk)
set_option Elab.async false

def check (d : Nat) : Nat → Nat → Nat → Bool
  | 0,x,y => !(x.testBit 0) && y.testBit 0
  | n+1,x,y =>
    ((x &&& 3) == (y &&& 3)) &&
    (decide (d≤n) || !((x ||| y).testBit (2*n+1))) &&
    check d n (Ray.hop x) (Ray.hop y)

private theorem next (x u : Nat) : Ray.walk (Ray.hop x) u=Ray.walk x (u+1) := by
  induction u with
  | zero => rfl
  | succ u ih => rw [Ray.walk,ih];rfl

theorem last {d n x y : Nat} (h : check d n x y=true) :
    (Ray.walk x n).testBit 0=false ∧ (Ray.walk y n).testBit 0=true := by
  induction n generalizing x y with
  | zero => simpa [check,Ray.walk] using h
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    simpa only [next] using ih h.2

theorem pass {d n x y : Nat} (h : check d n x y=true) (u : Nat) (l : u<n) :
    ((Ray.walk x u) &&& 3)=((Ray.walk y u) &&& 3) ∧
      (n-u≤d → ((Ray.walk x u) ||| (Ray.walk y u)).testBit (2*(n-u)-1)=false) := by
  induction n generalizing x y u with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at h
    cases u with
    | zero =>
      refine ⟨eq_of_beq h.1.1,?_⟩
      intro e
      have v := h.1.2
      rw [decide_eq_false (show ¬d≤n by omega),Bool.false_or,Bool.not_eq_true'] at v
      rw [Ray.walk,Ray.walk,show 2*(n+1-0)-1=2*n+1 by omega]
      exact v
    | succ u =>
      simpa only [next,Nat.succ_sub_succ_eq_sub] using ih h.2 u (by omega)

/-- Most significant chunk first. Bit zero lies on ray −8801.
The eastern 29 input cells start on ray −27 and are supplied separately. -/
def strip : Nat :=
  [0x00000000000000000000000000000000000000000000002e906fc07de06538d4,
   0xf30e71672f0b7973f0b89c9d0147b17bdf0080bc4bc667658b12c9605157e45e,
   0xa8ad26587176c68c041d02b927893dd1437adde0a3ce0fc51a67dde568a68cd5,
   0x09acf33c4f08fc3a2ce63316751a41100c7b3e88eb2c2314e52bb9141e21b165,
   0x54aa2e474302aa315917ca737528dc4924c1e2fd45f8a2f80dfc5a1591926ab6,
   0xa262787bee4cbd217c145b7c69959591a5f20516f870229ffa9e9006b19c79a5,
   0x4440057344f6414f7b79c56110c40d7e2864c014036978364b1d2ac303d38a51,
   0xbbf1e5e1830dfd69dbbb2a664f1b1204eb3d587b01c6efaf9bc2328e07f1ec2c,
   0xf3abbb5d525d8b921e59333ade567b62ac0290daf6c7dbfc2e44ee37aba25b58,
   0x6d19923d50415940aa0defc56ef1746d5e6a8fdd2cf64d6e8482c961d34354ee,
   0x895ba0ee52075bb04e370d07e156d258d418a9b4239ab86b8c693cee14fd4f94,
   0x59f82b276a57ead1a3cc704d94759d03558180e83ebaa29976e2cc877a197401,
   0xb9a2f7e182f67b21ee5361c89914a5d69221a950eda09b4af449bc91b2034115,
   0xaa69942fe4fd51723a3d156f524bbd47270deeeb8012cf2f4034b16d46419e2f,
   0x549a236c22bb5602cb7192b3fadf142b6113f3ba8b8a94c57216cf8dd7ef856e,
   0x341234bd0bd136f7545909f1f8e66c978c779acfa8b3827e7545ed64296d4e34,
   0x7992808c0e9c2fe59ce5804d98bf2b1ed80ee62c9858639dc9d06ff6f09bc39b,
   0x923bf3ae8b8b25127b706dabef6eff350aa0e6e2d3130a07695a086d8970b77b,
   0x0acdba3c5846bc2559e9f9cd98798a6d1ce5dccd98eb56d6588f2e5e0b909fff,
   0xdf711e7f9e88f776f56ca9dd85d1e2ed5be02361dea6a5c1c38cecce9edd2ec3,
   0x48407eb88616f38e1cf71f5aae31cf1b1603d9f571680bf0674f9969e307ed9e,
   0x2bc533c25f7d1b2a5e581eb9a9366c730eae98b0a30a0e06661c3692f906aa67,
   0x1cdadc27f940cd1961707125d069c028f9a40e51bcacfea0984ddd114af93fb8,
   0xd1f9978fcb0b7412a4bbf31462aa78461160158e601300c10ffa14fe07f10de1,
   0x22193df05e99e2007e9846e4d5efd8fd2ddb6b04b3d50f4573e4f6717155461d,
   0xaf2e86391d991832fe69647ec92ea37225c91078932b8f1232952d72cf6979d2,
   0xacaffd13b5409cabc3427d4174ec46356635ce0c5962e282c11be4b0ebdc73b4,
   0x399aa4e2ef7630eaa66d63807fd481623bd28114232d3a98ad66b9a3498f244d,
   0xc36e582974fd1860ed9ec6cc7e693aee4cbd8b75b994d2382593d054c9c054f8,
   0x616c779575abd50e6dfb3b00173214b20810c12e51f4645a7a487843bd368627,
   0x415533fd35bc69667cd2c4d83bacec364125670127255ea99701f1f97165c05e,
   0x5af202ce70c7c8ff2c9212fadda1e8700dd02e696fa2aa0ec6e779815f65720b,
   0x5626b179f2ca8efdb738d94e88e92d7f6f8258922a6a5c1e6a5b095f96b5088f,
   0x5c06285d25e3ed2374f201a1df2478317ce8a263607ede2b7d3379a49199c148,
   0x880cd3a8490b6aa926221f9bc22c59ef83cf3523cc76f64cabd15822827e4efe].foldl
   (fun t r => (t <<< 256) ||| r) 0

def packed (b : Bool) : Nat :=
  ((if b then 371647677 else 369101182) <<< 8774) ||| strip

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem certificate : check 4387 7163 (packed false) (packed true)=true := by decide +kernel

end Rule30.Penta.Bridge
