import Rule30.QuickLibraryBridge7

/-! A complete prefix and edge certificate for a 26-tick transport. -/
namespace Rule30.Quick.Seven.Library

def bridge9Cmd := pulse 0x2e9a000 0x41fff
def bridge9 := Wire.of 26 bridge9Cmd

namespace Bridge9

private def rows : Bool → Bool → Nat → Bank
  | false, false, 0 => ⟨20,10,0xfd5dfdd5dfc55dfbd5df9d5df855df5d5df3d5df1d5df055df⟩
  | false, false, 1 => ⟨19,7,0x1b51072a20cd4418a882951046a2085441⟩
  | false, false, 2 => ⟨18,6,0xf5b8f56e3b5b8e56e355b8cd6e3⟩
  | false, false, 3 => ⟨17,3,0x748d6a46a5235⟩
  | false, false, 4 => ⟨16,2,0xdf555f55⟩
  | false, false, 5 => ⟨16,2,0xc1554155⟩
  | false, false, 6 => ⟨16,2,0xe3556355⟩
  | false, false, 7 => ⟨16,2,0xb5553555⟩
  | false, false, 8 => ⟨16,3,0xd55595555555⟩
  | false, false, 9 => ⟨16,3,0xf555d5555555⟩
  | false, false, 10 => ⟨16,3,0xd55555551555⟩
  | false, false, 11 => ⟨16,4,0xd555b55555553555⟩
  | false, false, 12 => ⟨16,3,0xd55595555555⟩
  | false, false, 13 => ⟨16,3,0xf555d5555555⟩
  | false, false, 14 => ⟨16,3,0xd55455541554⟩
  | false, false, 15 => ⟨16,4,0xd556b55655563556⟩
  | false, false, 16 => ⟨16,3,0xd55295525552⟩
  | false, false, 17 => ⟨16,3,0xf55ed55e555e⟩
  | false, false, 18 => ⟨16,3,0xd54355431543⟩
  | false, false, 19 => ⟨16,4,0xd565b56555653565⟩
  | false, false, 20 => ⟨16,3,0xd53c953c553c⟩
  | false, false, 21 => ⟨16,3,0xf5c6d5c655c6⟩
  | false, false, 22 => ⟨16,3,0xd46a546a146a⟩
  | false, false, 23 => ⟨16,4,0xd6aab6aa56aa36aa⟩
  | false, false, 24 => ⟨16,3,0xd2aa92aa52aa⟩
  | false, false, 25 => ⟨16,3,0xfeabdeab5eab⟩
  | false, false, 26 => ⟨16,32,0xfea8faa8eaa8e6a8e2a8dea8daa8d2a8caa8c2a8baa8aaa8a2a89aa892a88aa882a87aa86aa866a85ea852a84aa842a83aa836a82aa822a81aa812a80aa802a8⟩
  | false, true, 0 => ⟨20,17,0xfdf5ff5f5fedf5fd5f5fcdf5fbdf5fb5f5f95f5f8df5f85f5f7df5f6df5f55f5f35f5f15f5f0df5f05f5f⟩
  | false, true, 1 => ⟨19,8,0xe82835050660a0b4141482825050460a084141⟩
  | false, true, 2 => ⟨18,4,0xf8d8f636358d8ce363⟩
  | false, true, 3 => ⟨17,2,0x26a6a3535⟩
  | false, true, 4 => ⟨16,2,0xd5d555d5⟩
  | false, true, 5 => ⟨16,2,0xd4555455⟩
  | false, true, 6 => ⟨16,2,0xd6d556d5⟩
  | false, true, 7 => ⟨16,2,0xd2555255⟩
  | false, true, 8 => ⟨16,2,0xdfd55fd5⟩
  | false, true, 9 => ⟨16,2,0xc0554055⟩
  | false, true, 10 => ⟨16,2,0xe0d560d5⟩
  | false, true, 11 => ⟨16,2,0xb1553155⟩
  | false, true, 12 => ⟨16,3,0xdb559b555b55⟩
  | false, true, 13 => ⟨16,3,0xe955c9554955⟩
  | false, true, 14 => ⟨16,3,0xff547f542f54⟩
  | false, true, 15 => ⟨16,4,0xe156815661560156⟩
  | false, true, 16 => ⟨16,5,0xc352b352835233520352⟩
  | false, true, 17 => ⟨16,7,0xdd5ec55e9d5e855e655e5d5e055e⟩
  | false, true, 18 => ⟨16,9,0xe543cd43c543bd438d436d4345433d430d43⟩
  | false, true, 19 => ⟨16,12,0xed65d565c565a5659565856575656d6545653d6525651565⟩
  | false, true, 20 => ⟨16,16,0xfd3cf53ced3ccd3cc53cbd3cb53ca53c953c7d3c6d3c553c453c353c253c153c⟩
  | false, true, 21 => ⟨16,17,0xfdc6f5c6edc6d5c6bdc6b5c6a5c695c685c67dc675c66dc655c635c625c615c605c6⟩
  | false, true, 22 => ⟨16,17,0xfc6af46ad46acc6abc6ab46aa46a946a8c6a846a7c6a546a346a246a146a0c6a046a⟩
  | false, true, 23 => ⟨16,16,0xfeaaf6aad6aaceaabeaab6aa96aa8eaa86aa7eaa76aa56aa36aa16aa0eaa06aa⟩
  | false, true, 24 => ⟨16,13,0xf2aad2aacaaab2aa92aa8aaa82aa72aa52aa32aa12aa0aaa02aa⟩
  | false, true, 25 => ⟨16,14,0xfeabdeabdaabc6abbeab9eab9aab86ab7aab5eab3eab1eab1aab06ab⟩
  | false, true, 26 => ⟨16,32,0xfea8faa8eaa8e6a8e2a8dea8daa8d2a8caa8c2a8baa8aaa8a2a89aa892a88aa882a87aa86aa866a85ea852a84aa842a83aa836a82aa822a81aa812a80aa802a8⟩
  | true, false, 0 => ⟨27,10,0x3f577efeeaefdfc55dfbf7abbf7e7577efc2aefdf5d5dfbe7abbf7c7577ef82aefdf⟩
  | true, false, 1 => ⟨26,7,0x36a2041ca881066a20418a881052a20411a881042a2041⟩
  | true, false, 2 => ⟨25,6,0x3d6e1c7ab70e3b5b871cadc38d56e1c66b70e3⟩
  | true, false, 3 => ⟨24,3,0xe91935a91935291935⟩
  | true, false, 4 => ⟨23,2,0x37d7eaafafd5⟩
  | true, false, 5 => ⟨22,1,0x20a055⟩
  | true, false, 6 => ⟨21,1,0x11b0d5⟩
  | true, false, 7 => ⟨20,1,0xa9955⟩
  | true, false, 8 => ⟨19,1,0x2ef55⟩
  | true, false, 9 => ⟨18,1,0x22155⟩
  | true, false, 10 => ⟨17,1,0x17355⟩
  | true, false, 11 => ⟨16,1,0x1d55⟩
  | true, false, 12 => ⟨16,2,0xa5552555⟩
  | true, false, 13 => ⟨16,3,0xfd55bd557d55⟩
  | true, false, 14 => ⟨16,2,0x85540554⟩
  | true, false, 15 => ⟨16,3,0xcd568d560d56⟩
  | true, false, 16 => ⟨16,4,0xd552955275521552⟩
  | true, false, 17 => ⟨16,6,0xf55eb55e955e555e355e155e⟩
  | true, false, 18 => ⟨16,7,0xf543d543b5439543554335431543⟩
  | true, false, 19 => ⟨16,7,0xf565d565b5659565556535651565⟩
  | true, false, 20 => ⟨16,7,0xf53cd53cb53c953c553c353c153c⟩
  | true, false, 21 => ⟨16,7,0xf5c6d5c6b5c695c655c635c615c6⟩
  | true, false, 22 => ⟨16,7,0xf46ad46ab46a946a546a346a146a⟩
  | true, false, 23 => ⟨16,7,0xf6aad6aab6aa96aa56aa36aa16aa⟩
  | true, false, 24 => ⟨16,7,0xf2aad2aab2aa92aa52aa32aa12aa⟩
  | true, false, 25 => ⟨16,7,0xfeabdeabbeab9eab5eab3eab1eab⟩
  | true, false, 26 => ⟨16,32,0xfea8faa8eaa8e6a8e2a8dea8daa8d2a8caa8c2a8baa8aaa8a2a89aa892a88aa882a87aa86aa866a85ea852a84aa842a83aa836a82aa822a81aa812a80aa802a8⟩
  | true, true, 0 => ⟨27,17,0x7efafdff5f5fbfdbebf7f57d7efe6fafdfbdf5fbf6bebf7e57d7efc6fafdf85f5fbefbebf7db7d7efaafafdf35f5fbe2bebf7c37d7ef82fafdf⟩
  | true, true, 1 => ⟨26,8,0xe828106a0a0419828105a0a0414828104a0a041182810420a041⟩
  | true, true, 2 => ⟨25,4,0xf8d871ec6c38d6361c671b0e3⟩
  | true, true, 3 => ⟨24,2,0x9a99351a9935⟩
  | true, true, 4 => ⟨23,2,0x3577eaaaefd5⟩
  | true, true, 5 => ⟨22,1,0x2a2055⟩
  | true, true, 6 => ⟨21,1,0xb70d5⟩
  | true, true, 7 => ⟨20,1,0x91955⟩
  | true, true, 8 => ⟨19,1,0x7af55⟩
  | true, true, 9 => ⟨18,1,0xa155⟩
  | true, true, 10 => ⟨17,1,0x1b355⟩
  | true, true, 11 => ⟨16,1,0x9d55⟩
  | true, true, 12 => ⟨16,1,0xe555⟩
  | true, true, 13 => ⟨16,1,0x3d55⟩
  | true, true, 14 => ⟨16,2,0xc5544554⟩
  | true, true, 15 => ⟨16,2,0xed566d56⟩
  | true, true, 16 => ⟨16,2,0xa5522552⟩
  | true, true, 17 => ⟨16,3,0xfd5ebd5e7d5e⟩
  | true, true, 18 => ⟨16,2,0x85430543⟩
  | true, true, 19 => ⟨16,3,0xcd658d650d65⟩
  | true, true, 20 => ⟨16,4,0xd53c953c753c153c⟩
  | true, true, 21 => ⟨16,6,0xf5c6b5c695c655c635c615c6⟩
  | true, true, 22 => ⟨16,7,0xf46ad46ab46a946a546a346a146a⟩
  | true, true, 23 => ⟨16,7,0xf6aad6aab6aa96aa56aa36aa16aa⟩
  | true, true, 24 => ⟨16,7,0xf2aad2aab2aa92aa52aa32aa12aa⟩
  | true, true, 25 => ⟨16,7,0xfeabdeabbeab9eab5eab3eab1eab⟩
  | true, true, 26 => ⟨16,32,0xfea8faa8eaa8e6a8e2a8dea8daa8d2a8caa8c2a8baa8aaa8a2a89aa892a88aa882a87aa86aa866a85ea852a84aa842a83aa836a82aa822a81aa812a80aa802a8⟩
  | _, _, _ => ⟨0,0,0⟩

private def signs : Bool → Bool → Nat → Nat
  | false, false, 0 => 0x1830c180000a14204060c1830408081
  | false, false, 1 => 0x1020a14204060c2850204000
  | false, false, 2 => 0x8100001020204081
  | false, false, 3 => 0x81
  | false, false, 4 => 0x1
  | false, false, 5 => 0x1
  | false, false, 6 => 0x1
  | false, false, 7 => 0x204100
  | false, false, 8 => 0x408001
  | false, false, 9 => 0x204082
  | false, false, 10 => 0x81020c100
  | false, false, 11 => 0x810008100
  | false, false, 12 => 0x408001
  | false, false, 13 => 0x204082
  | false, false, 14 => 0x81020c100
  | false, false, 15 => 0x810008100
  | false, false, 16 => 0x408001
  | false, false, 17 => 0x204082
  | false, false, 18 => 0x81020c100
  | false, false, 19 => 0x810008100
  | false, false, 20 => 0x408001
  | false, false, 21 => 0x204082
  | false, false, 22 => 0x81020c100
  | false, false, 23 => 0x810008100
  | false, false, 24 => 0x408001
  | false, false, 25 => 0x1020416
  | false, true, 0 => 0x4081830c1838700001020e1c3060a14000060c3060c182040408081
  | false, true, 1 => 0x2040810408081060c1020204000
  | false, true, 2 => 0x810204081
  | false, true, 3 => 0x204000
  | false, true, 4 => 0x1
  | false, true, 5 => 0x1
  | false, true, 6 => 0x1
  | false, true, 7 => 0x1
  | false, true, 8 => 0x1
  | false, true, 9 => 0x1
  | false, true, 10 => 0x1
  | false, true, 11 => 0x204100
  | false, true, 12 => 0x408001
  | false, true, 13 => 0x204082
  | false, true, 14 => 0x8181
  | false, true, 15 => 0x204204020c100
  | false, true, 16 => 0x10208102850c04180
  | false, true, 17 => 0x102060c4080e1c0850418200
  | false, true, 18 => 0x1020a142040c1850a022020b120c380
  | false, true, 19 => 0x2042040a1450a1c3860c001c0880a345831e18482
  | false, true, 20 => 0x8104083060a14408122460c1e3c008042820d0a38684201c583
  | false, true, 21 => 0x4081830a14387122460c1e3c68d001c109062828e1c148061610401
  | false, true, 22 => 0x4082040a14387122458b1c3868d183000708346841e185031208401
  | false, true, 23 => 0x10208102850c18408183058b1428006042020b16104831008381
  | false, true, 24 => 0x1020810285102068d162c50a042020c18104830e04300
  | false, true, 25 => 0x408122468d1e3cd9b3a74b9702404162c209842814801
  | true, false, 0 => 0x1830c180000a14204060c1830408081
  | true, false, 1 => 0x1020a14204060c2850204000
  | true, false, 2 => 0x8100001020204081
  | true, false, 3 => 0x81
  | true, false, 4 => 0x0
  | true, false, 5 => 0x0
  | true, false, 6 => 0x0
  | true, false, 7 => 0x0
  | true, false, 8 => 0x0
  | true, false, 9 => 0x0
  | true, false, 10 => 0x0
  | true, false, 11 => 0x80
  | true, false, 12 => 0x204100
  | true, false, 13 => 0x204001
  | true, false, 14 => 0x408080
  | true, false, 15 => 0x81060c100
  | true, false, 16 => 0x408285000c201
  | true, false, 17 => 0x1830c181050a08201
  | true, false, 18 => 0x4081830c181050a08201
  | true, false, 19 => 0x4081830c181050a08201
  | true, false, 20 => 0x4081830c181050a08201
  | true, false, 21 => 0x4081830c181050a08201
  | true, false, 22 => 0x4081830c181050a08201
  | true, false, 23 => 0x4081830c181050a08201
  | true, false, 24 => 0x4081830c181050a08201
  | true, false, 25 => 0x102078f366c4162c20984
  | true, true, 0 => 0x4081830c1838700001020e1c3060a14000060c3060c182040408081
  | true, true, 1 => 0x2040810408081060c1020204000
  | true, true, 2 => 0x810204081
  | true, true, 3 => 0x204000
  | true, true, 4 => 0x0
  | true, true, 5 => 0x0
  | true, true, 6 => 0x0
  | true, true, 7 => 0x0
  | true, true, 8 => 0x0
  | true, true, 9 => 0x0
  | true, true, 10 => 0x0
  | true, true, 11 => 0x0
  | true, true, 12 => 0x0
  | true, true, 13 => 0x80
  | true, true, 14 => 0x1
  | true, true, 15 => 0x1
  | true, true, 16 => 0x204100
  | true, true, 17 => 0x204001
  | true, true, 18 => 0x408080
  | true, true, 19 => 0x81060c100
  | true, true, 20 => 0x408285000c201
  | true, true, 21 => 0x1830c181050a08201
  | true, true, 22 => 0x4081830c181050a08201
  | true, true, 23 => 0x4081830c181050a08201
  | true, true, 24 => 0x4081830c181050a08201
  | true, true, 25 => 0x102078f366c4162c20984
  | _, _, _ => 0

set_option maxRecDepth 9000
set_option maxHeartbeats 10000000

private theorem table : ∀ m v : Bool, ∀ i : Fin 26,
    Link (bridge9Cmd i.val) (rows m v i.val) (rows m v (i.val+1)) (signs m v i.val) := by
  intro m v
  cases m <;> cases v <;> decide +kernel

theorem proof : Gate bridge9 0 := by
  intro m v
  have a := verify (s:=rows m v) (key:=signs m v) (table m v)
  rw [show rows m v 0=slot m v by cases m <;> cases v <;> rfl,
    show rows m v 26=target (pick 0 m v) by cases m <;> cases v <;> rfl] at a
  exact a

end Bridge9
end Rule30.Quick.Seven.Library
