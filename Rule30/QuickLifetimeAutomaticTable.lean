import Rule30.QuickLifetimeMemory

/-!
Four finite prefix traces for a preloaded command. The high end
of every trace may receive an arbitrary fresh bit at each tick.
-/
namespace Rule30.Quick.Seven.Life.Preload
open Lifetime (Box states cmd Pass InBox)

def first (a : Bool) := if a then 1 else 4
def stop (a b : Bool) := first a+latency a b

def pattern (a b : Bool) : Nat :=
  0x7846 ||| ((!a).toNat <<< 8) ||| ((!b).toNat <<< 9)

def cells : Bool → Bool → Nat → Box
  | false, false, 0 => ⟨1,0x7b46⟩
  | false, false, 1 => ⟨2,0x896a096a⟩
  | false, false, 2 => ⟨3,0xdf2b9f2b1f2b⟩
  | false, false, 3 => ⟨4,0xe1e8a1e841e821e8⟩
  | false, false, 4 => ⟨6,0xf22de22db22d722d622d322d⟩
  | false, false, 5 => ⟨6,0xdf65b7659f655f6537651f65⟩
  | false, false, 6 => ⟨8,0xe13cd13cc13ca13c913c513c413c213c⟩
  | false, false, 7 => ⟨9,0xfbc6f3c6e3c6dbc6b3c673c663c65bc633c6⟩
  | false, false, 8 => ⟨9,0xdc6ac86ab46a9c6a5c6a486a346a1c6a086a⟩
  | false, false, 9 => ⟨12,0xfcaae6aad6aac6aaa6aa9caa96aa7caa56aa46aa26aa1caa⟩
  | false, false, 10 => ⟨14,0xfaaaf2aaeaaae7aad2aabaaaa7aa87aa7aaa6aaa52aa3aaa27aa07aa⟩
  | false, false, 11 => ⟨16,0xf8aadeaacaaac8aab8aaaaaa8aaa88aa78aa5eaa4aaa38aa2aaa1eaa0aaa08aa⟩
  | false, false, 12 => ⟨20,0xfaaaeaaaddaadaaacdaac2aaaaaaa2aa9daa9aaa8daa7daa7aaa6aaa4daa42aa22aa1daa1aaa0daa⟩
  | false, false, 13 => ⟨22,0xf6aaf4aaeaaae6aae4aad4aab6aaaaaaa4aa94aa8aaa84aa76aa74aa66aa4aaa44aa2aaa24aa14aa0aaa04aa⟩
  | false, false, 14 => ⟨28,0xffaafaaaf7aaefaaeaaadaaacfaabfaabaaab7aaaaaa9aaa97aa92aa8faa7faa7aaa6faa6aaa57aa3faa3aaa37aa2aaa1aaa17aa12aa0faa⟩
  | false, false, 15 => ⟨25,0xfeaaf0aaeaaad0aacaaac0aabeaab0aaaaaaa0aa90aa8aaa80aa70aa6aaa50aa4aaa40aa3eaa30aa2aaa20aa10aa0aaa00aa⟩
  | false, false, 16 => ⟨28,0xfaaaf9aaf1aaeaaae1aadaaad9aac2aac1aab9aab1aaaaaa9aaa99aa82aa81aa7aaa71aa6aaa61aa59aa42aa39aa2aaa1aaa19aa02aa01aa⟩
  | false, false, 17 => ⟨27,0xeeabeaabe6abceabc6abc2abb2abaeabaaab9aab8eab8aab86ab82ab6aab66ab62ab4eab4aab32ab2eab2aab1aab0eab0aab06ab02ab⟩
  | false, false, 18 => ⟨32,0xfaa8f2a8eaa8e2a8dea8daa8d2a8caa8c6a8baa8b6a8aaa8a2a89ea89aa892a88aa886a87aa872a86aa866a862a85ea83aa836a82aa822a81aa812a80aa806a8⟩
  | false, false, 19 => ⟨30,0xfeadf6adeaade2addaadd2adcaadc2adbeadbaadb6adaaad9ead9aad92ad8aad7aad76ad6aad5ead52ad4aad42ad3ead3aad36ad2aad1ead1aad0aad⟩
  | false, false, 20 => ⟨30,0xfea5faa5eaa5e6a5e2a5dea5daa5d2a5caa5c2a5aaa5a2a59aa592a58aa582a57aa56aa566a55ea552a54aa542a536a52aa522a51aa512a50aa502a5⟩
  | false, false, 21 => ⟨33,0xfebcfabcf6bceabce6bcdebcdabcd2bcc6bcc2bcbebcbabcb6bcaabc9abc8abc86bc7abc76bc6abc66bc5ebc52bc4abc42bc3ebc3abc36bc2abc1abc0abc06bc02bc⟩
  | false, false, 22 => ⟨29,0xfa86ea86e686de86da86d286ca86c286ba86aa869a8692868a86868682867a866a8666865e8652864a8642863a862a861a8612860a8606860286⟩
  | false, false, 23 => ⟨27,0xfecafacaeacae6cadecadacacacac6cac2cabecabacaaaca9aca8aca86ca7aca6aca66ca5eca4aca42ca3eca3aca2aca1aca0aca06ca⟩
  | false, false, 24 => ⟨21,0xfa7aea7ae67ada7aca7ac27aba7aaa7a9a7a8a7a827a7a7a6a7a667a4a7a427a3a7a2a7a1a7a0a7a027a⟩
  | false, false, 25 => ⟨20,0xfb8aeb8ae78adb8acb8ac78abb8aab8a9b8a8b8a878a7b8a6b8a678a4b8a3b8a2b8a1b8a0b8a078a⟩
  | false, false, 26 => ⟨15,0xf8dae8dad8dac8dab8daa8da98da88da78da68da48da38da28da18da08da⟩
  | false, false, 27 => ⟨13,0xfd4aed4add4acd4aad4a9d4a8d4a7d4a6d4a4d4a2d4a1d4a0d4a⟩
  | false, false, 28 => ⟨12,0xf57ae57ad57aa57a957a857a757a657a457a257a157a057a⟩
  | false, false, 29 => ⟨15,0xfd0af50aed0acd0abd0ab50a950a8d0a7d0a6d0a550a3d0a350a150a0d0a⟩
  | false, false, 30 => ⟨14,0xf59ad59ac59ab59aa59a959a859a759a559a459a359a259a159a059a⟩
  | false, true, 0 => ⟨1,0x7946⟩
  | false, true, 1 => ⟨2,0x8f6a0f6a⟩
  | false, true, 2 => ⟨3,0xd12b912b112b⟩
  | false, true, 3 => ⟨4,0xfbe8bbe85be83be8⟩
  | false, true, 4 => ⟨4,0xc82d882d482d082d⟩
  | false, true, 5 => ⟨5,0xfc65dc659c657c651c65⟩
  | false, true, 6 => ⟨6,0xe6bca6bc86bc46bc26bc06bc⟩
  | false, true, 7 => ⟨9,0xfa86ea86ca86ba868a867a866a863a860a86⟩
  | false, true, 8 => ⟨10,0xdacacacaaaca9aca8aca7aca4aca2aca1aca0aca⟩
  | false, true, 9 => ⟨12,0xfa7aea7ada7aaa7a9a7a8a7a7a7a6a7a4a7a2a7a1a7a0a7a⟩
  | false, true, 10 => ⟨12,0xfb8aeb8adb8aab8a9b8a8b8a7b8a6b8a4b8a2b8a1b8a0b8a⟩
  | false, true, 11 => ⟨12,0xf8dae8dad8daa8da98da88da78da68da48da28da18da08da⟩
  | false, true, 12 => ⟨12,0xfd4aed4add4aad4a9d4a8d4a7d4a6d4a4d4a2d4a1d4a0d4a⟩
  | false, true, 13 => ⟨12,0xf57ae57ad57aa57a957a857a757a657a457a257a157a057a⟩
  | false, true, 14 => ⟨15,0xfd0af50aed0acd0abd0ab50a950a8d0a7d0a6d0a550a3d0a350a150a0d0a⟩
  | false, true, 15 => ⟨14,0xf59ad59ac59ab59aa59a959a859a759a559a459a359a259a159a059a⟩
  | true, false, 0 => ⟨1,0x7a46⟩
  | true, false, 1 => ⟨2,0x8bea0bea⟩
  | true, false, 2 => ⟨3,0xd82b982b182b⟩
  | true, false, 3 => ⟨4,0xec68ac684c682c68⟩
  | true, false, 4 => ⟨6,0xf6ade6ada6ad76ad66ad26ad⟩
  | true, false, 5 => ⟨6,0xfaa5baa592a57aa53aa512a5⟩
  | true, false, 6 => ⟨7,0xfebccabcbebc8abc4abc3ebc0abc⟩
  | true, false, 7 => ⟨9,0xfa86da86c2869a8682867a8642861a860286⟩
  | true, false, 8 => ⟨11,0xeacae6cac6caaaca8aca86ca66ca4aca2aca0aca06ca⟩
  | true, false, 9 => ⟨14,0xfa7aea7ada7aca7aba7aaa7a9a7a8a7a7a7a6a7a3a7a2a7a1a7a0a7a⟩
  | true, false, 10 => ⟨12,0xeb8adb8acb8aab8a9b8a8b8a7b8a6b8a4b8a2b8a1b8a0b8a⟩
  | true, false, 11 => ⟨12,0xf8dae8dad8daa8da98da88da78da68da48da28da18da08da⟩
  | true, false, 12 => ⟨12,0xfd4aed4add4aad4a9d4a8d4a7d4a6d4a4d4a2d4a1d4a0d4a⟩
  | true, false, 13 => ⟨12,0xf57ae57ad57aa57a957a857a757a657a457a257a157a057a⟩
  | true, false, 14 => ⟨15,0xfd0af50aed0acd0abd0ab50a950a8d0a7d0a6d0a550a3d0a350a150a0d0a⟩
  | true, false, 15 => ⟨14,0xf59ad59ac59ab59aa59a959a859a759a559a459a359a259a159a059a⟩
  | true, true, 0 => ⟨1,0x7846⟩
  | true, true, 1 => ⟨2,0x8cea0cea⟩
  | true, true, 2 => ⟨3,0xd72b972b172b⟩
  | true, true, 3 => ⟨4,0xf1e8b1e851e831e8⟩
  | a, b, _ => states (a && b) (moment (a && b))

private def route : Bool → Bool → Nat → Nat
  | false, false, 0 => 0x1
  | false, false, 1 => 0x408080
  | false, false, 2 => 0x81060c100
  | false, false, 3 => 0x1830210282
  | false, false, 4 => 0x81060c0030210282
  | false, false, 5 => 0x2041830e1c0850c08200
  | false, false, 6 => 0x81040820410200850418383
  | false, false, 7 => 0x204102060c2850214106061c404
  | false, false, 8 => 0x10208102851428108082c4830e04300
  | false, false, 9 => 0x102060c204102050a1830006062420b1a14381
  | false, false, 10 => 0x204102060c2040c18489162c60c022418a0c386851e1c400
  | false, false, 11 => 0x2040e1c408122468d2040891002420e0e4c78524186031404582
  | false, false, 12 => 0x2042040a1430610203871c3878f2244993204000a022c20e10503922a246831c10602
  | false, false, 13 => 0x20410208103060e1c4081c388912850c992c58a95023810f0c4c59a1460b893630905200c680
  | false, false, 14 => 0x8104081830810408162c60c1a3470e2040b162e5cc182a5400c023418f0840495261ca082a24b0a20108852418702
  | false, false, 15 => 0x8104082040e1c58b102068d1c388102244d1a2c5899304382100e5459b105ca062a1cc0932289051e0c600
  | false, false, 16 => 0x40818308102850e1c408122458b142881022449123264d1a2c58a95043c2110a48394125c5982e24c8c24149861c04680
  | false, false, 17 => 0x2040a14387183058b1428912264ca143a74c993468c182e5c2940e58315187869f3620e093a2ca0520088831e04700
  | false, false, 18 => 0x102060c2040e1c408142868d162c70e1e3c912264cd1a366ce9d3264b9700381110648294084c3962e20c09362ce0c240ca862004700
  | false, false, 19 => 0x1020a14306102050a1a3458b1c3878f20409933264d9b3a74b97023c1100a4c394146069c1668a072a20b0936309042614883
  | false, false, 20 => 0x10208103060a14408122458b1e3c60c264ca143a750203468c1804442130c54417166c79f1870c8a3a34f0e2610b07240c801
  | false, false, 21 => 0x4081830a143060e1c408142860c162c70e2040891264cd9b3060b1604401910a4c3140e545191a7059a2a1cb082e24d8c26149042008781
  | false, false, 22 => 0x81060c2040c18387102058b122468d1e3cc183468a952850993023418f08403121058599125ca07302878322147021a04600
  | false, false, 23 => 0x20418308102850c184891020387142858b1a349932244810022c18d083828f12503921e1480626206831808581
  | false, false, 24 => 0x81060c2040a144080c1850a1830912204070e022818c08344130c44785241c6031608480
  | false, false, 25 => 0x102060c2040c182850e1c4891a3460c162c007042418a0c385841a144821004380
  | false, false, 26 => 0x4081830a14306102058b1428006042028c120c5841008381
  | false, false, 27 => 0x4081830a14408142848900181080a2c5041008381
  | false, false, 28 => 0x204183081050a1a3458b022018a0a307061208380
  | false, false, 29 => 0x2041020c18387102068d1830007042428c1610605140c401
  | false, false, 30 => 0x2042040a14408142870e162c088083028d18107861208380
  | false, true, 0 => 0x1
  | false, true, 1 => 0x408080
  | false, true, 2 => 0x81060c100
  | false, true, 3 => 0x102020c181
  | false, true, 4 => 0x2041830210100
  | false, true, 5 => 0x408285000c201
  | false, true, 6 => 0x2042850c18107100c200
  | false, true, 7 => 0x4082040a144890014107100c301
  | false, true, 8 => 0x60c285102050a12240060a2c5041008381
  | false, true, 9 => 0x102060c408142848900181080a2c5041008381
  | false, true, 10 => 0x102060c408142848900181080a2c5041008381
  | false, true, 11 => 0x102060c408142848900181080a2c5041008381
  | false, true, 12 => 0x102060c408142848900181080a2c5041008381
  | false, true, 13 => 0x204183081050a1a3458b022018a0a307061208380
  | false, true, 14 => 0x2041020c18387102068d1830007042428c1610605140c401
  | false, true, 15 => 0x2042040a14408142870e162c088083028d18107861208380
  | true, false, 0 => 0x1
  | true, false, 1 => 0x408080
  | true, false, 2 => 0x81060c100
  | true, false, 3 => 0x1830414201
  | true, false, 4 => 0x8108100030210282
  | true, false, 5 => 0x1830c180030a08201
  | true, false, 6 => 0x60c2040e1c1880c08281
  | true, false, 7 => 0x81060c204142840802182090e08280
  | true, false, 8 => 0x102060c204102058b14281890a346040e04300
  | true, false, 9 => 0x102060c2850c18408162c50a0018108120c5841008381
  | true, false, 10 => 0x4081830a14408142848900181080a2c5041008381
  | true, false, 11 => 0x102060c408142848900181080a2c5041008381
  | true, false, 12 => 0x102060c408142848900181080a2c5041008381
  | true, false, 13 => 0x204183081050a1a3458b022018a0a307061208380
  | true, false, 14 => 0x2041020c18387102068d1830007042428c1610605140c401
  | true, false, 15 => 0x2042040a14408142870e162c088083028d18107861208380
  | true, true, 0 => 0x1
  | true, true, 1 => 0x408080
  | true, true, 2 => 0x81060c100
  | true, true, 3 => 0xa14f9f22b1611
  | _, _, _ => 0

abbrev Check (a b : Bool) (d : Nat) :=
  Pass (cmd (23+d)) (cells a b d) (cells a b (d+1)) (route a b d) ∧
  ∀ i : Fin (cells a b d).size,
    let x := (cells a b d).get i.val
    (x%256=45 ∨ x%256=234 ↔ d=first a) ∧ (d=first a → x.testBit 7=a)

set_option maxRecDepth 7000
set_option maxHeartbeats 4000000

private theorem exhaustive : ∀ a b : Bool, ∀ d : Fin 31, d.val<stop a b → Check a b d.val := by
  decide +kernel

theorem sizes : ∀ a b : Bool, 0<first a ∧ first a<stop a b ∧ stop a b≤31 := by decide

theorem enter {x : Nat} {a b : Bool} (e : x%65536=pattern a b) : InBox x (cells a b 0) := by
  have p := (show ∀ a b : Bool, 0<(cells a b 0).size ∧ pattern a b=(cells a b 0).get 0
    by decide +kernel) a b
  exact ⟨⟨0,p.1⟩,e.trans p.2⟩

theorem exit : ∀ a b : Bool, cells a b (stop a b)=states (a && b) (moment (a && b)) := by
  intro a b
  cases a <;> cases b <;> rfl

theorem checked {a b : Bool} {d : Nat} (h : d<stop a b) : Check a b d :=
  exhaustive a b ⟨d,by have := sizes a b;omega⟩ h

end Rule30.Quick.Seven.Life.Preload
