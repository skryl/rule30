import Rule30.Quad.GliderTableLoop

/-! A routing instruction, a two-cell memory and a variable-time
transfer. Every transfer returns a lookup marker. A one delays
the next operation by 46 additional ticks. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet Plan.Packed
open Table (Cut)

abbrev Pair := Bool × Bool

def clear : Nat :=
  0x18f542e718cccef7aaf6b4fe49aa31be7a4bb9dda014c41678e87ea0ced526ac32c2b67044e0e2b48e28e4ea9ced9dbd5fa8e80f0655e15c10a936ef442be8c0fee30b70093c3dfb1afbe1a4c89a16e678019c3b6abe72b621d78678fed30aee24fe7e963da1ff36e5801911421e5d24ab10fa0fd561274f58155b1a05a068b3f767e7a8ee7ae766ace62cc4d49ae6fe5f0d4bd4fdead8a654f8650c5b01a37bc3c97e0b8d7091388c8d0e3d80a7226fe6200221e8fce03121aab3549ab0cb0ad9c113838ad238a393aa73b676f57ea3a03c1957857042a4dbbd70c80b69d302d1ea2d8b4fb5dd0d90cef66927a16022c9db6168d9843bfbb2e32aae9e4ae4b95eddd0e754e10d670357bd37a60a2e10766dfaa3aa1c3574d02a1fdb9a0b58408d664607f191026a820cafdf7acc8ee300b9924aa0e7a4dc94316c068def0f25f82e35c244e2323438f6029c89bf98800887a3f380c486aa

def force : Nat :=
  0x976688dfc0e0bcd12c80748f300beed9c8f17fea6e42c4154cfe5c530d568ab2048eb194ce1d53beb081afb87aac717a0410a77d235818efffab138bf47f65e3542ab7113ee3e251d0461c50870f2861e45063c885bd95f8e027aabedcf56394aea82d5b6a14f01394a6792ea0f444765ab4e3142a3edf3259adba933ffa5e13c947034cf6c964da098f92714e8005bbaf7969b6d507c8fc9aa0766ca806ab9540abbc3bafced21dbd2f05d25c1ea39ff3fcd61a5e63ad8565d6b4ea05f7323ac65338754efac206bee1eab1c5e810429df48d6063bffeac4e2fd1fd96d73f8e1316d0e2bec12db3d66fff444652d1c5155f21e4ec6bf30a1aff1ae9e4ae4b95eddd0e754e10d670357bd37a60a2e10766dfaa3aa1c3574d02a1fdb535ebff4e8d6238844681b4dd9117e3d78ea49d4b3f120395fed02300c316c068def0f25f82e35c244e2323438f6029c89bf98800887a3f380c486aa

def transfer : Nat :=
  0xc7aa1738c66677bd57b5a7f24d518df3d25dceed00a620b3c743f50676a935619615b382270715a471472754e76cedeafd47407832af0ae08549b77ae1905eea111dfd47c6ee66b1d7dabae999934e8f8c157665f001ae874c32c3c6555df287bed319c4a7f7c4cb218cbf666901cccaec0ad9648b555baceabef156348f1eb89a19284630398e321a66702e3ce5f1353bade8af5758c5edb51d2865c6bd545c7f47f1e8488b272ae672a730aa10ba17636c67127481569564caa2eb0d64092ba85002e5aa6e9b9dd5852e89f76068a1a57fcaf3837e09e804b0eb02cb64c15a84323f818c6a8cfde6ebeac9a260dcfbd01db803b91683982df95574f25725caf6ee873aa7086b381abde9bd30517083b36fd51d50e1aba68150fedcd05ac2046b32303f8c88135410657efbd664771805cc9255073d26e4a1971a04bb3446fe0705e6896403a479805f76ce478bff53721620aa67f2e2986a935619615b382270715a471472754e76cedeafd47407832af0ae08549b77ae19016d3a605a3d45b169f6bba1b219decd24f42c04593b6c2d1b30877f765c6555df287bed319c4a7f7c4cb218cbf666901cccaec0ad9648b555baceabef156348f1eb89a19284630398e321a66702e3ce5f1353bade8af5758c5edb51d

def card : Pair → Nat
  | (false,false) => clear
  | (false,true) => Table.track
  | (true,false) => Table.record
  | (true,true) => force

def time (v : Bool) := 2860+46*v.toNat

def driver (b q : Bool) : Cut :=
  ⟨0,2753+Table.span q,join 1 2753 (card (b,b)) (Table.mark q)⟩

def meter (q v : Bool) : Cut :=
  ⟨36,3760+Table.span q,join 1 3760 transfer (Table.redirect q v)⟩

def progress (u : Cut) (t n : Nat) : Cut := ⟨u.tick+t,n,evolve u.raw t⟩

def merge : Nat → Cut
  | 0 => progress (driver false false) 841 1689
  | 1 => progress (driver true false) 203 2529
  | 2 => progress (meter false false) 38 3731
  | _ => progress (meter false true) 346 3341

def half : Nat → Cut
  | 2 => progress (meter false false) 1240 2163
  | _ => progress (meter false true) 1560 1789

def finish (v : Bool) : Cut := ⟨36+time v,Table.span (!v),Table.mark (!v)⟩

def output : Nat → Cut
  | 0 => Table.goal false
  | 1 => Table.goal true
  | 2 => finish false
  | _ => finish true

end Rule30.Quad.Glider.Choice
