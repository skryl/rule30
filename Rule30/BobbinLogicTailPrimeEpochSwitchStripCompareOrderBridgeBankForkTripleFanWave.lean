import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanTrace

/-! A proposed 32-tick continuation to the right of the exact
tap. The initial word is checked for closure under the local
rule and for a high on every needed intermediate ray. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
open Plan.Packed (ones ones_bit)
set_option maxRecDepth 5200
set_option maxHeartbeats 1300000

def size := 4254

def start :=
  0x1a39af6d882a7ead4f4c3cf315a1d7e62bda486b02de92d17fabaef618d6517b3acbec8707ab9df5a35d7722cefac48831f1006ef412433267b4153298a5332d9d6de396949ad707e566c62663b82e2e9b0730c18480d252e0baeb12a4d6bf7066f320d7dd0774f3af58dfa44097fea18f243b4042dd7f1892a0fa4e90a5f5cf28357af666134f88e48be88082d2658b85ad44b21719052cc9055a25b5155839307b4a5bf3d637abcf4f7ae40a938982c8dd73962c3bcc7d509c1e0b00db8f47a5d791e16f52970a4b9bce32e95d6889136162755f339fe2d8fadf902ec1414d2390e2a665bb0e1daef43fa9b94dd2f24551c5ceb04a29e2d2a7e9885b8d28e3666897bd996e9d1ce8d78f0f250351ba43da89922b2a05c912bb2628c324a58dce580ee27ff99fba2ff2e1c365a23d655d9ffc6bdbddc820bced94ae38ae0f317903838bfff31748d02b55adcac0cc23e9444f52cb355cc7216a272cd1371dd971ad9aa4c7133eb686e43ed7a565efe96ea4aa1d19781f27b402c7fa7717717c0e527b7f5d5bbfa24dbb0a948a4de40c44e754f4ed21235ce5787272fd54e3e2b07816e2cb7503edc6096ddbf4573ded58c003dbb8aead4854251f6ed752bf90b3adca6b1279e620e6f8020f15559d9ba4490d04999f7253c91b4a291d334e24b816f43d09561e955495f54cb3304ad980fc55b462b32a26fcae0979de5d4ebcce3a60415ccc6b3ea35a55e590253f932aef3ece

def force (z t : Nat) :=
  (((Fork.advance z) >>> 2) <<< 2) ||| (if initialWord.testBit t then 2 else 0)

def drive : Nat → Nat
  | 0 => start
  | t+1 => force (drive t) ((t+1)%32)

def state (t j : Nat) := (drive (t%32)).testBit j

def seen : Nat → Nat
  | 0 => 0
  | t+1 => seen t ||| drive t

theorem closure : (drive 32 &&& ones (size+1))=drive 0 := by decide +kernel

theorem complete : (seen 32 &&& ones (size+1))=ones (size+1)-1 := by decide +kernel

theorem low : ∀t : Fin 32,
    (drive t.val).testBit 0=false ∧ (drive t.val).testBit 1=initialWord.testBit t.val := by
  decide +kernel

private theorem someAt {n j : Nat} (h : (seen n).testBit j=true) :
    ∃t : Nat,t<n ∧ (drive t).testBit j=true := by
  induction n with
  | zero => simp [seen] at h
  | succ n ih =>
    rw [seen,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨u,l,g⟩ := ih h
      exact ⟨u,by omega,g⟩
    exact ⟨n,by omega,h⟩

theorem reset (j : Nat) (l : j<size) : ∃t : Nat,t<32 ∧ (drive t).testBit (j+1)=true := by
  have g := congrArg (fun w : Nat => w.testBit (j+1)) complete
  have b : ones (size+1)-1=(ones size <<< 1) := by decide +kernel
  simp only [Nat.testBit_and,ones_bit,decide_eq_true (by omega : j+1<size+1),Bool.and_true,b,
    Nat.testBit_shiftLeft,decide_eq_true (by omega : 1≤j+1),Bool.true_and,Nat.add_sub_cancel,
    decide_eq_true l] at g
  exact someAt g

private theorem forceStep (z t i : Nat) :
    (force z t).testBit (i+2)=localRule (z.testBit i) (z.testBit (i+1)) (z.testBit (i+2)) := by
  have g : (if initialWord.testBit t then 2 else 0 : Nat).testBit (i+2)=false := by
    apply Nat.testBit_lt_two_pow
    have a := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤i+2 by omega)
    split <;> omega
  simp only [force,Nat.testBit_or,g,Bool.or_false,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    decide_eq_true (by omega : 2≤i+2),Bool.true_and,Nat.add_sub_cancel]
  rw [show 2+i=i+2 by omega,Fork.advance,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,decide_eq_true (by omega : 2≤i+2),
    decide_eq_true (by omega : 1≤i+2),Bool.true_and,Bool.true_and,Nat.add_sub_cancel,
    show i+2-1=i+1 by omega]
  rfl

theorem law (t i : Nat) (l : i+2≤size) :
    state (t+1) (i+2)=localRule (state t i) (state t (i+1)) (state t (i+2)) := by
  unfold state
  have a := forceStep (drive (t%32)) ((t%32+1)%32) i
  rw [←drive] at a
  by_cases z : t%32=31
  · have g := congrArg (fun w : Nat => w.testBit (i+2)) closure
    simp only [Nat.testBit_and,ones_bit,decide_eq_true (by omega : i+2<size+1),Bool.and_true] at g
    rw [z] at a
    rw [show (t+1)%32=0 by omega,z,←g]
    exact a
  rw [show (t+1)%32=t%32+1 by omega]
  exact a

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
