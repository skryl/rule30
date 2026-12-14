import Rule30.QuickEchoToken

/-!
The 512 program words each have two vacant data cells, at indices
6 and 13. For every assignment and both comparison choices the
second hit occurs by absolute tick 437. There is no clock cutoff.
-/
namespace Rule30.Quick.Dispatch.Feed
open Return (Safe resume)

def table (useB : Bool) (h : Fin 16) : Nat :=
  match useB.toNat*16+h.val with
  | 0 => 0xfaec4f8fd3e78e38e5d27078a276c408004c7a72106b09c0374da35ecda5af408084d37d6a03e87c07c43e9b85bf14e811bf
  | 1 => 0x000b1d09a44d79f213ee4923a270e4f1142c7de5192424d281eeae48bcc180410384c794d174687c01094a98109f049ac217
  | 2 => 0x8705502167c244e240c759902e4c844c17767de501329d12a643075ec7e0c68e8ac5c00d59aed610cc2e42b910af6e00159a
  | 3 => 0x76ad1f38f6024f0ab02725aa0f28e4f2552098998d5c4bd5b64ec01d38f083cfb3b2f1187a17b8fde9de023a641b2f010017
  | 4 => 0x3c439713a1005c9a13e8e4e01800251f6444ba670424fe95327245972603608ed184d0cdc1f3a454d470203c7b8a2e4fd686
  | 5 => 0x41c84f3b5407e18a13eed5d8021a844a6f54d8e61424e75437e325972271c7c4bb84de957178c60d33fb44dff1885eea9137
  | 6 => 0x7a8acf49448488b213e0f182123ce4f0004605f7334046558f3c45970013aa7b5184ce25c978c671d10f203c1d830c1e8017
  | 7 => 0x00094fcba1c7916365c224faf1e28077996a48958f07269f3688ed9712b5600002734968f0013a6c54181e0fe7244c918a17
  | 8 => 0x9b67453d76427a58f6c71010698e0977a362380f1f5447d33977664ff1a388be3192e8713b73c0f07fff1081338b6fdc590d
  | 9 => 0xef2acf1c374b809315e7a402d730251049700515880c431a0f24011f1147e0c002d05eb94977782cb201406890b72fefc017
  | 10 => 0x73c2977091439d7bc7fcf85a09186973e8567dd0915400942e11cf011e002be76ab2e92451ded07001ce6cd893a92fd44a17
  | 11 => 0x100bcf3b774b9ef0b409c05bf8e0a849fc209a68864736198e456880ca662da59a92ff997ba4c66037bd7a3a7998351bc017
  | 12 => 0x4624cf9105424992e207c88a10e0c44beb6227d48460e0c28e814f0104212b5c72e5de90b9797af0ab9154c935b72e001037
  | 13 => 0x226b4503d3404fe1e21ee0b0075c2cf000465471b35dff8c0e23c74f72d4a40f2a76fd11c1e454dc53f01a0659332e08c617
  | 14 => 0xfd41cf49b7a03ed2801f2d100108244c62682b9d17421fde81854696f4c18fd21370537841a2083c5484405908887f2f0a17
  | 15 => 0x082b4549356784bb07e111a0f860080c862c0483ab409dde81f6ed973b34efa24176d3803a14c81cd0fb785fe12552761217
  | 16 => 0xfaec4f8fd3e78e38e5d27078a276c408004c7a72106b09c0374da35ecda5af408084d37d6a03e87c07c43e9b85bf14e811bf
  | 17 => 0x47afcf22d42693e8915d10e034cc0107052098928d04f9523724a59739830bfec2242ead7b703c25d4050a4a2bad4133971d
  | 18 => 0x10ab1d41d7cb880333eff059a4a8e4f0104c7b9d1c060ec9869961c0c5a420421884dd04397938fdef2446ba48181241df26
  | 19 => 0x76ad1f38f6024f0ab02725aa0f28e4f2552098998d5c4bd5b64ec01d38f083cfb3b2f1187a17b8fde9de023a641b2f010017
  | 20 => 0x2287452261e822ebd7a90913e8bee5d4c20e7f9d967fd2018e0388de92148ea6f237249d2b6e228d72262ab656376dfc8217
  | 21 => 0x3c674ff9d4268fd8a5fe602bf270e8f7da201a06af721c018e4c6751bf71c389418010b4fb7fcab58a140a05118f0c935217
  | 22 => 0x3f874f90b0224768d73161e161d260cbfb785dec9c65ff50378f064f9093ee8092e5d3dd631862ed1799385c4e0f05de0f3a
  | 23 => 0x3d6b58ce9426872a5647042008aa644be76227afbe35c39a02ef6880f5f3683bf2e21fb83977c8fcff5014c875946ddfd40e
  | 24 => 0x4e44970075c0932365d28c0a03d601c939622480a75ddb9c8f4943009c31c7e5b284d06dd301e818d72124de78852fca1037
  | 25 => 0xe8844f73a4a0f9c95410c01a08cc10945350049ba70d165e177e214ff9460da16214c2005a113a7097793abce80e4dc34617
  | 26 => 0x22e04fc1c6a40123922f0803f38271d7c97005e0ac5de1828923c300f941c8fb4ac5dcbcf003d68010007adb94ab12ff0e31
  | 27 => 0xfca6cf0245ac4ea3341220e0f1c05808781a04210665d29cb2ff865e8f96019f6214c3a5b974a6088f83123c7ebb35100a17
  | 28 => 0x4624cf9105424992e207c88a10e0c44beb6227d48460e0c28e814f0104212b5c72e5de90b9797af0ab9154c935b72e001037
  | 29 => 0x22cb4fc422a29273815e3189df2c5452017a0523993a7491867fc28807f6e440237048a829743ce4824c740be8256ce14617
  | 30 => 0x7601cf11b4c06069e5c88890febcc4743b6224938765f890210f835cba30caa13af6f378fb73c4d0d4c45cf4ff172ee41037
  | _ => 0x082b4549356784bb07e111a0f860080c862c0483ab409dde81f6ed973b34efa24176d3803a14c81cd0fb785fe12552761217

def program (s : Bool) (g h : Fin 16) := (table s h >>> (25*g.val))%2^25
def seed (s : Bool) (g h : Fin 16) (a b : Bool) :=
  program s g h ||| (a.toNat <<< 6) ||| (b.toNat <<< 13)

def keep (s a b : Bool) := if s then b else a

def test (p q v : Bool) (x t : Nat) :=
  (data x == p) && search (fun y u => (data y == q) && (u≤437))
    (resume (replace x v)) (t+8) 54

abbrev Good (x : Nat) (p q v : Bool) :=
  Safe x ∧ search (test p q v) (resume x) 5 54=true

abbrev Checked (s : Bool) (h : Fin 16) :=
  ∀ g : Fin 16, ∀ a b v : Bool, Good (seed s g h a b)
    (Program.value g a b) (Program.value h (keep s a b) v) v

set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

theorem clear : ∀ s : Bool, ∀ g h : Fin 16,
    (program s g h).testBit 6=false ∧ (program s g h).testBit 13=false := by decide +kernel

private theorem c0_0 : Checked false 0 := by decide +kernel
private theorem c0_1 : Checked false 1 := by decide +kernel
private theorem c0_2 : Checked false 2 := by decide +kernel
private theorem c0_3 : Checked false 3 := by decide +kernel
private theorem c0_4 : Checked false 4 := by decide +kernel
private theorem c0_5 : Checked false 5 := by decide +kernel
private theorem c0_6 : Checked false 6 := by decide +kernel
private theorem c0_7 : Checked false 7 := by decide +kernel
private theorem c0_8 : Checked false 8 := by decide +kernel
private theorem c0_9 : Checked false 9 := by decide +kernel
private theorem c0_10 : Checked false 10 := by decide +kernel
private theorem c0_11 : Checked false 11 := by decide +kernel
private theorem c0_12 : Checked false 12 := by decide +kernel
private theorem c0_13 : Checked false 13 := by decide +kernel
private theorem c0_14 : Checked false 14 := by decide +kernel
private theorem c0_15 : Checked false 15 := by decide +kernel
private theorem c1_0 : Checked true 0 := by decide +kernel
private theorem c1_1 : Checked true 1 := by decide +kernel
private theorem c1_2 : Checked true 2 := by decide +kernel
private theorem c1_3 : Checked true 3 := by decide +kernel
private theorem c1_4 : Checked true 4 := by decide +kernel
private theorem c1_5 : Checked true 5 := by decide +kernel
private theorem c1_6 : Checked true 6 := by decide +kernel
private theorem c1_7 : Checked true 7 := by decide +kernel
private theorem c1_8 : Checked true 8 := by decide +kernel
private theorem c1_9 : Checked true 9 := by decide +kernel
private theorem c1_10 : Checked true 10 := by decide +kernel
private theorem c1_11 : Checked true 11 := by decide +kernel
private theorem c1_12 : Checked true 12 := by decide +kernel
private theorem c1_13 : Checked true 13 := by decide +kernel
private theorem c1_14 : Checked true 14 := by decide +kernel
private theorem c1_15 : Checked true 15 := by decide +kernel

theorem checked (s : Bool) (h : Fin 16) : Checked s h := by
  obtain ⟨i,l⟩ := h
  match s,i with
  | false,0 => exact c0_0
  | false,1 => exact c0_1
  | false,2 => exact c0_2
  | false,3 => exact c0_3
  | false,4 => exact c0_4
  | false,5 => exact c0_5
  | false,6 => exact c0_6
  | false,7 => exact c0_7
  | false,8 => exact c0_8
  | false,9 => exact c0_9
  | false,10 => exact c0_10
  | false,11 => exact c0_11
  | false,12 => exact c0_12
  | false,13 => exact c0_13
  | false,14 => exact c0_14
  | false,15 => exact c0_15
  | true,0 => exact c1_0
  | true,1 => exact c1_1
  | true,2 => exact c1_2
  | true,3 => exact c1_3
  | true,4 => exact c1_4
  | true,5 => exact c1_5
  | true,6 => exact c1_6
  | true,7 => exact c1_7
  | true,8 => exact c1_8
  | true,9 => exact c1_9
  | true,10 => exact c1_10
  | true,11 => exact c1_11
  | true,12 => exact c1_12
  | true,13 => exact c1_13
  | true,14 => exact c1_14
  | true,15 => exact c1_15
  | _,_+16 => omega

end Rule30.Quick.Dispatch.Feed
