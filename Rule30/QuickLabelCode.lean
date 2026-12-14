import Rule30.QuickLog
import Rule30.QuickProgram

/-!
Program table for a tagged pair of dependent gates.
Each row holds the 16 choices for g. The low 26 bits of an entry
are the data-independent program, the other six give the clock length.
-/
namespace Rule30.Quick.Label.Code

def table (j : Nat) : Nat :=
  match j with
  | 0 => 0x5d26059777a8fd005e5694a4622c7b58511267316e4772bd561eb0956b95d4a64bc6f11057cb6f386b95a0d05e3ae458644430e8ac103b335503fbc16206396e
  | 1 => 0x50e5fb745608208c57d22b934c4dafc169e4131e5a0710fc593683ca55edd16b4c11b11048e4e0045a7bec9d60ea763864f6d5d75bd61f405812aa294e24eb9f
  | 2 => 0x5de29d1757e7ffbc5479631a6ddcf9a5680098a14c82e711508272d54a615d0760020ab4549d0c586e3e0a48665ccf4855f52d795e50044350e2718d53e50b42
  | 3 => 0x6231715d5c244b6555d29dd0549dd3aa51c4d4b353f8977c4662d8fd4d2dc12b4fb8789054392af448ec9f9063b338d85230b390461156f2484f354160e65e2e
  | 4 => 0x55133974544c92bc590ddbbe5cef88be561741af6889676b4424f0155a24a99d643c6395551f91f4593d0f56703b3f0e44ed45c444ec5cc049292bf74255d167
  | 5 => 0x488a0cf43426818c5812f2554dc9ec9e444866214a6af5f24a6543c25076a91e466bd11053a126e1621954c860774eb846244ec451d1bc494932700f549ae992
  | 6 => 0x4c80079755d53ee049f5f86a578cee00501ed6ab4dd7b21b483c38e34bcbe62f49db9fb44bacad344e419267548ad8b84c3db8775cf8df9e4899094159c6079e
  | 7 => 0x4879c8e139012cd44f996e2657f2e6ae4f8ee90b5bfaa7114c77c43e452b28b14876f6c35408dc0c5523ffd64879d87847abdd794e162040400f35414c3fb7bb
  | 8 => 0x5094374f5091d86c58803135581df5864e4a1a945823df51504822db4a1da59154102ab4582082d84903d4904c3a9f3849d783d14c8504404439fb0249d705a6
  | 9 => 0x4dc9d08449edfcf4493394065c4df412520a36b94feab4434a13e00d46185e2a4a78a710504cbca4547e09104e0ac800466821794a134c405072e76f52559512
  | 10 => 0x538cedcc4bcecef943fc37ff4ce5c2ea5a071f6f57fe9e9d53e6b64d46321be94e7c20f9525eb458512f979055d0d97f5654a13961e6275c4a5636d945ef5ebb
  | 11 => 0x50ec6b944a08ec3448e64c8d4c940ae35532b5db4928009d50f4398d4cfdc9823c1e2b104475cf38539c9f905bd10de7508499db54119aa04c21ecbb6226c192
  | 12 => 0x4c87f7a13d0b42bc4d09a06149fbd03a4a0f376b3e2a62e444fd28233c747f6a5105ec314039045844e4ab9057da8e7841177f794e405f083c110f354bead1bb
  | 13 => 0x4813bb943c22bc8c404ae9d049d2b1bc4c462a474cff0f24444710df466935914011d14847a1e6f44dd261104de7f678408daf794ff9ace843874210553b4b43
  | 14 => 0x48ee6f9740039c7c403bd7ff490e983a48393a4755e4e4fc4097cc75407ee266447e5eb43ce66c0c4a032b30441063b855025f085792fce8484f02104dd7af69
  | 15 => 0x44907d4f3a03e58c403ba6b54a33b7714a512ceb47ca1f2d4c43d615404e9fca44892f79484086f453976b30492e45d843ea8c60587141e948711441579ee992
  | 16 => 0x5d26059777a8fd005e5694a4622c7b58511267316e4772bd561eb0956b95d4a64bc6f11057cb6f386b95a0d05e3ae458644430e8ac103b335503fbc16206396e
  | 17 => 0x4e69b4f466478dec53d04fff5c39d7bc62362db95fb9df244fd478e34c98dd07581deb0c591e4af45c9bba3e502558a65d2686b74ffbfcc05be7c4414c9437b3
  | 18 => 0x580766e15dc8d3d45023c87064851f175d11d9d662068e6c512a82a3507e5646488b8b10525eec945bb3eda5644029583b8b43795e12f22f550b06556cf7196d
  | 19 => 0x6231715d5c244b6555d29dd0549dd3aa51c4d4b353f8977c4662d8fd4d2dc12b4fb8789054392af448ec9f9063b338d85230b390461156f2484f354160e65e2e
  | 20 => 0x664c236577dbef5154f7ec105dc5e0f3587129816a34d7db49c87b154c0845824a111110440211f45e229c39604bf0d25bc190f95e1f69314e4cca6f5fc842a6
  | 21 => 0x48f9af045048fde048746526509fb99a59ce0c7961e6fa1b4d07cd06679186833e6deb0c4bb491f444e21667638baaee4e5bdd79604fe6e94c4677fc68927e92
  | 22 => 0x4ff9413745338d044ba0e2464a64329859fe5a474882090b44ef4f154673a6f54d03b8905813b0144f8740a74c485178510ae3d45fb8020e50802455562f273e
  | 23 => 0x4c257d37448baad443bc0eb55049fe004e22b8bb5e5404434bc63bb9567c406341f6470c5234ca4c44e05790481f15b853f25e50427dcc494ce45b074c8948b8
  | 24 => 0x50fb2bcf508b9193580274f058e3863f6121674751cf6b11520be00d54045aa351ff82c855c50c5849055b9059e08f385422db775fa09d9d479bba554c4216bb
  | 25 => 0x493e79744d0a8dec55f5b11a5527ea0559cabfa255e8465c401c673543b4987b3c120b104c87b4585e51ef105bd54258544e99734c8a24405086db774c9fdebb
  | 26 => 0x5442c2d35479cdbf5228e4f05d2635bf4fa3b9214130eb11508508d54ba160ca441f8b1058137f384dc4fbba68809a25411200f9561c5cff5e2c0d7d53a9ee00
  | 27 => 0x4913a8e84827a5e14bfdb54a4ce947fa4c72b9114025fb11422561d545f80d91444df9484fea3ef44c82fb905899e5d853d3250b4812f7c540908141590cc938
  | 28 => 0x4c87f7a13d0b42bc4d09a06149fbd03a4a0f376b3e2a62e444fd28233c747f6a5105ec314039045844e4ab9057da8e7841177f794e405f083c110f354bead1bb
  | 29 => 0x444230844a73ea4c425a0e224a02a5da48ed12ab4e5420fc44fb088d4deb87c6407bcf004494ca4c404492bf4c4b3dd847b9cd734c9067084933fd4150206708
  | 30 => 0x41f0233740073254464a17ff487898fa481dff6b4a66b21b42487a55448a571746525110551b0ac852411d27452ba8b84a7a43794de83cff409fc0f759e0e47b
  | _ => 0x44907d4f3a03e58c403ba6b54a33b7714a512ceb47ca1f2d4c43d615404e9fca44892f79484086f453976b30492e45d843ea8c60587141e948711441579ee992

def index (west : Bool) (h : Fin 16) := h.val+16*west.toNat
def entry (g h : Fin 16) (west : Bool) := (table (index west h) >>> (32*g.val)) % 2^32
def rounds (g h : Fin 16) (west : Bool) := entry g h west >>> 26
def program (g h : Fin 16) (west : Bool) := entry g h west % 2^26

def seed (g h : Fin 16) (west a b : Bool) :=
  0x7d ||| (a.toNat <<< 1) ||| (b.toNat <<< 7) ||| (program g h west <<< 8)

def second (h : Fin 16) (west a b v : Bool) := Program.value h (if west then a else b) v

abbrev Checked (g h : Fin 16) (west a b v : Bool) :=
  let x := seed g h west a b
  let n := rounds g h west
  n≤43 ∧ Return.Safe x ∧ enable (Return.resume x)=a ∧
    check x n (Program.value g a b) v (second h west a b v)=true

abbrev Good (h : Fin 16) (west : Bool) :=
  ∀ g : Fin 16, ∀ a b v : Bool, Checked g h west a b v

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

private theorem c0_0 : Good 0 false := by decide +kernel
private theorem c0_1 : Good 1 false := by decide +kernel
private theorem c0_2 : Good 2 false := by decide +kernel
private theorem c0_3 : Good 3 false := by decide +kernel
private theorem c0_4 : Good 4 false := by decide +kernel
private theorem c0_5 : Good 5 false := by decide +kernel
private theorem c0_6 : Good 6 false := by decide +kernel
private theorem c0_7 : Good 7 false := by decide +kernel
private theorem c0_8 : Good 8 false := by decide +kernel
private theorem c0_9 : Good 9 false := by decide +kernel
private theorem c0_10 : Good 10 false := by decide +kernel
private theorem c0_11 : Good 11 false := by decide +kernel
private theorem c0_12 : Good 12 false := by decide +kernel
private theorem c0_13 : Good 13 false := by decide +kernel
private theorem c0_14 : Good 14 false := by decide +kernel
private theorem c0_15 : Good 15 false := by decide +kernel
private theorem c1_0 : Good 0 true := by decide +kernel
private theorem c1_1 : Good 1 true := by decide +kernel
private theorem c1_2 : Good 2 true := by decide +kernel
private theorem c1_3 : Good 3 true := by decide +kernel
private theorem c1_4 : Good 4 true := by decide +kernel
private theorem c1_5 : Good 5 true := by decide +kernel
private theorem c1_6 : Good 6 true := by decide +kernel
private theorem c1_7 : Good 7 true := by decide +kernel
private theorem c1_8 : Good 8 true := by decide +kernel
private theorem c1_9 : Good 9 true := by decide +kernel
private theorem c1_10 : Good 10 true := by decide +kernel
private theorem c1_11 : Good 11 true := by decide +kernel
private theorem c1_12 : Good 12 true := by decide +kernel
private theorem c1_13 : Good 13 true := by decide +kernel
private theorem c1_14 : Good 14 true := by decide +kernel
private theorem c1_15 : Good 15 true := by decide +kernel

theorem certified (h : Fin 16) (west : Bool) : Good h west := by
  match west,h with
  | false,⟨0,_⟩ => exact c0_0
  | false,⟨1,_⟩ => exact c0_1
  | false,⟨2,_⟩ => exact c0_2
  | false,⟨3,_⟩ => exact c0_3
  | false,⟨4,_⟩ => exact c0_4
  | false,⟨5,_⟩ => exact c0_5
  | false,⟨6,_⟩ => exact c0_6
  | false,⟨7,_⟩ => exact c0_7
  | false,⟨8,_⟩ => exact c0_8
  | false,⟨9,_⟩ => exact c0_9
  | false,⟨10,_⟩ => exact c0_10
  | false,⟨11,_⟩ => exact c0_11
  | false,⟨12,_⟩ => exact c0_12
  | false,⟨13,_⟩ => exact c0_13
  | false,⟨14,_⟩ => exact c0_14
  | false,⟨15,_⟩ => exact c0_15
  | true,⟨0,_⟩ => exact c1_0
  | true,⟨1,_⟩ => exact c1_1
  | true,⟨2,_⟩ => exact c1_2
  | true,⟨3,_⟩ => exact c1_3
  | true,⟨4,_⟩ => exact c1_4
  | true,⟨5,_⟩ => exact c1_5
  | true,⟨6,_⟩ => exact c1_6
  | true,⟨7,_⟩ => exact c1_7
  | true,⟨8,_⟩ => exact c1_8
  | true,⟨9,_⟩ => exact c1_9
  | true,⟨10,_⟩ => exact c1_10
  | true,⟨11,_⟩ => exact c1_11
  | true,⟨12,_⟩ => exact c1_12
  | true,⟨13,_⟩ => exact c1_13
  | true,⟨14,_⟩ => exact c1_14
  | true,⟨15,_⟩ => exact c1_15
  | _,⟨_+16,l⟩ => omega

end Rule30.Quick.Label.Code
