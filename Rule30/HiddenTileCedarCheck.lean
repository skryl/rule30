import Rule30.HiddenTileSpruceCode

/-! A pulse reaches one raw Queue and a stationary Mast receiver.
The receiver returns the result of the generated launch as one bit.
The common upper profile is required through site 4339 only. -/
namespace Rule30.HiddenTile.Cedar
open Turn (Prefix)

def extend (u : Prefix) : Nat → Prefix
  | 0 => u
  | n+1 => match extend u n with | (k,v) => Spruce.grow (k,v) (14*n) 14

def made (s : Bool) := extend (Pine.train s 400) 131

def pulse (s : Bool) : Nat :=
  if s then 0x127e5759ee8cc25cc2971596f9966de47270d883441e71c9c41c2597d7a864d6ee3f319b179164ed8d5bd482ef237b6f62e8a06460a32abc1f58e82bd5082201743b2e950e046ca1fc8cfd3adc38b2d1717710f0e7ae3eccbb3c1a5a331bee5194a52fbd2781d42e8e39ffcfa91f3f68a53c5dcd12fe4fec14e5579ee96dc11abe92ee3fcc9afbe0ee5fd8d6e3f2317bf23ab789f65df7f9257eb41c45474b9f7942c30fac3f1eeb4f6c3ae8754a6c9f00a0c9da9c63bbd3eb2af97abd530ae41caad3d140578a8aaf53fc518605260267860107a20ed40c9c5e83eecdb261b2f44ef6092a99f701426873754cd841a19b213a92581866878422d5d159243760bd0596a3c52e59b488d528618d2ce0a4f44896646380cfa8b015ab80af41dda199cd3f4b9f99cb47df26197dd21f42214a0221e2aa72dd382ef655d093519e3a64d73f34aa3df05dab8aac5ff5358ef554a14bf2e7806e725faf3b687312a01d271c5d8b13c9ad94d5e17f49f2295e08c4409470a50b765998402a5b46336b45f54c9951b371bed82082a7c499835832ab8f7c691a51380aa994c420af57b4c918cf380caab3630f3685204073b28ba946c1857a784cfe63c1e7e2d6fa9ac90dea5af8e84989f765291020612df8d218fb98b75afd38b48c992c4bc5750d2fdd462ff41ef22553c3d2066db1c10fe502f0dc910ab095c8d0d8321a72249b11c020c5718d51fd7c2dec8329432591e992d71d0b03bc5627cf
  else 0x3d8883c5c16be53c4191443342514f7d9b2ae785d4385444f72390b2383b8f03b0ffc0d1508284fa21034bb5c244acaf27f59e73081b1bf8bfaa16f2662c0ca87dd1ce214ac7e68c4f12bd626e87846c1af2dfc49b4a82c0349f954d1bbd52918a85a7c1f87fbf85ec5b3afa01d959137def8fd6a94b26b66c16469075f0aa3462de9cb7c08c31f8551b0243bdc9029424a895af540e9dd032398ea41430e5a3323ddfb7cd1dd45ebb9b927a21bbd1d7309bbc2fe220be3ef53208eeee8af7dba25fb408c253b2dd95eb3e5762e879fed42dcd89e862dcac49097227f69492a8f409511ff5d95a07823afb08e7f7ba047974e7f68816e7d24e6757697eac3e4f9e4cc58b5875bab71d2fedf82ecd55e2d242a6ee4fa5315b2428314d8ec500bc68ff359670effb98e81dcf13ffc846e6d090d8ababda00bf50ba1229c5f09c0997d8afdb79694bf00b27870e88605f9e67243de445cbe62ac86aeb254046e26cb1d7dbab0d11738ff0d501c962d8848089d6a5c030997bd50863ba67c498ee719d015e18a311311802f1e286c40ff9d4a3a001f87b5b7d25323c202f5742045db6142af20ce2b20134ba20d9ddf1c4519c60f3a65a83fc952c5704b9a5104baeb60aed63fa01a59ef0446ee85d2263ac363abafbe285839f17d8072618c234d39236313713f2b8aa9db5f767dac5c4f9eaa4f758c2f4c62a2048b84ed018bf8b7fb3d75023ef3b26d9d2818cf37d16b7e0f3e183437c5322

def guard := 0x35a135c72029c7
def seed (s : Bool) := 2^54*pulse s+guard
def lock (s : Bool) := if s then 3374 else 266

set_option exponentiation.threshold 9000
set_option maxHeartbeats 60000000
set_option maxRecDepth 48000

theorem verified : ∀s,4286≤(made s).1 ∧ (made s).2%2^4286=pulse s := by
  decide +kernel

theorem window : ∀s,((seed s)>>>709)%2^232=Spruce.image s := by decide +kernel
theorem accept : ∀s,Mast.pass s 0 (seed s) (lock s)=true := by decide +kernel
theorem vetoes : Mast.veto (seed true) 0 738 3164=true ∧
    Mast.veto (seed true) 98 831 3500=true := by decide +kernel

end Rule30.HiddenTile.Cedar
