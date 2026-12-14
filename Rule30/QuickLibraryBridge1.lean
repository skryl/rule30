import Rule30.QuickLibraryRoots

/-! A complete prefix and edge certificate for a 27-tick transport. -/
namespace Rule30.Quick.Seven.Library

def bridge1Cmd := pulse 0x5ff5b85 0x2078
def bridge1 := Wire.of 27 bridge1Cmd

namespace Bridge1

private def rows : Bool → Bool → Nat → Bank
  | false, false, 0 => ⟨20,10,0xfd5dfdd5dfc55dfbd5df9d5df855df5d5df3d5df1d5df055df⟩
  | false, false, 1 => ⟨19,7,0x1b51032a204d4408a880951006a2005440⟩
  | false, false, 2 => ⟨18,6,0xf5b8356e0b5b8256e055b80d6e0⟩
  | false, false, 3 => ⟨17,3,0x748c6a4625231⟩
  | false, false, 4 => ⟨16,2,0xdf5b5f5b⟩
  | false, false, 5 => ⟨16,2,0xc1494149⟩
  | false, false, 6 => ⟨16,2,0xe37f637f⟩
  | false, false, 7 => ⟨16,2,0xb5013501⟩
  | false, false, 8 => ⟨16,3,0xd58295825582⟩
  | false, false, 9 => ⟨16,3,0xf4c6d4c654c6⟩
  | false, false, 10 => ⟨16,3,0xd76a576a176a⟩
  | false, false, 11 => ⟨16,4,0xd12bb12b512b312b⟩
  | false, false, 12 => ⟨16,3,0xdbe89be85be8⟩
  | false, false, 13 => ⟨16,3,0xe82dc82d482d⟩
  | false, false, 14 => ⟨16,3,0xfc657c652c65⟩
  | false, false, 15 => ⟨16,4,0xe6bc86bc66bc06bc⟩
  | false, false, 16 => ⟨16,5,0xca86ba868a863a860a86⟩
  | false, false, 17 => ⟨16,7,0xdacacaca9aca8aca7aca4aca1aca⟩
  | false, false, 18 => ⟨16,9,0xfa7aea7ada7aaa7a8a7a7a7a4a7a2a7a0a7a⟩
  | false, false, 19 => ⟨16,12,0xfb8aeb8adb8aab8a9b8a8b8a7b8a6b8a4b8a2b8a1b8a0b8a⟩
  | false, false, 20 => ⟨16,12,0xf8dae8dad8daa8da98da88da78da68da48da28da18da08da⟩
  | false, false, 21 => ⟨16,12,0xfd4aed4add4aad4a9d4a8d4a7d4a6d4a4d4a2d4a1d4a0d4a⟩
  | false, false, 22 => ⟨16,12,0xf57ae57ad57aa57a957a857a757a657a457a257a157a057a⟩
  | false, false, 23 => ⟨16,15,0xfd0af50aed0acd0abd0ab50a950a8d0a7d0a6d0a550a3d0a350a150a0d0a⟩
  | false, false, 24 => ⟨16,14,0xf59ad59ac59ab59aa59a959a859a759a559a459a359a259a159a059a⟩
  | false, false, 25 => ⟨16,15,0xfceaf4eaecead4eacceabceab4ea94ea8cea7cea6cea54ea34ea14ea0cea⟩
  | false, false, 26 => ⟨16,12,0xf72bd72bb72ba72b972b872b772b572b372b272b172b072b⟩
  | false, false, 27 => ⟨16,13,0xf9e8f1e8d1e8c9e8b9e8b1e891e889e879e851e831e811e809e8⟩
  | false, true, 0 => ⟨20,17,0xfdf5ff5f5fedf5fd5f5fcdf5fbdf5fb5f5f95f5f8df5f85f5f7df5f6df5f55f5f35f5f15f5f0df5f05f5f⟩
  | false, true, 1 => ⟨19,8,0xe82815050260a034140482805050060a004140⟩
  | false, true, 2 => ⟨18,4,0xf8d83636058d80e360⟩
  | false, true, 3 => ⟨17,2,0x26a623531⟩
  | false, true, 4 => ⟨16,2,0xd5db55db⟩
  | false, true, 5 => ⟨16,2,0xd4495449⟩
  | false, true, 6 => ⟨16,2,0xd6ff56ff⟩
  | false, true, 7 => ⟨16,2,0xd2015201⟩
  | false, true, 8 => ⟨16,2,0xdf025f02⟩
  | false, true, 9 => ⟨16,2,0xc1864186⟩
  | false, true, 10 => ⟨16,2,0xe2ca62ca⟩
  | false, true, 11 => ⟨16,2,0xb67b367b⟩
  | false, true, 12 => ⟨16,3,0xd38893885388⟩
  | false, true, 13 => ⟨16,3,0xfcdddcdd5cdd⟩
  | false, true, 14 => ⟨16,3,0xc74547450745⟩
  | false, true, 15 => ⟨16,4,0xe96c896c696c096c⟩
  | false, true, 16 => ⟨16,5,0xdf26af269f262f261f26⟩
  | false, true, 17 => ⟨16,5,0xe1faa1fa61fa41fa21fa⟩
  | false, true, 18 => ⟨16,6,0xf20ae20ab20a720a620a320a⟩
  | false, true, 19 => ⟨16,6,0xdf1ab71a9f1a5f1a371a1f1a⟩
  | false, true, 20 => ⟨16,8,0xe1aad1aac1aaa1aa91aa51aa41aa21aa⟩
  | false, true, 21 => ⟨16,9,0xfaaaf2aae2aadaaab2aa72aa62aa5aaa32aa⟩
  | false, true, 22 => ⟨16,9,0xdeaacaaab6aa9eaa5eaa4aaa36aa1eaa0aaa⟩
  | false, true, 23 => ⟨16,12,0xfaaae2aad2aac2aaa2aa9aaa92aa7aaa52aa42aa22aa1aaa⟩
  | false, true, 24 => ⟨16,14,0xfeaaf6aaeaaae6aadeaab6aaaaaa8aaa76aa66aa5eaa36aa2aaa0aaa⟩
  | false, true, 25 => ⟨16,16,0xeaaadaaad2aac2aabaaaaaaa9aaa92aa6aaa52aa42aa3aaa2aaa1aaa12aa02aa⟩
  | false, true, 26 => ⟨16,16,0xfeabeaabe6abdeabcaabbeabaaab8aab86ab6aab66ab5eab4aab3eab2aab06ab⟩
  | false, true, 27 => ⟨16,32,0xfea8faa8eaa8e6a8e2a8dea8daa8d2a8caa8c2a8baa8aaa8a2a89aa892a88aa882a87aa86aa866a85ea852a84aa842a83aa836a82aa822a81aa812a80aa802a8⟩
  | true, false, 0 => ⟨27,10,0x3f577efeeaefdfc55dfbf7abbf7e7577efc2aefdf5d5dfbe7abbf7c7577ef82aefdf⟩
  | true, false, 1 => ⟨26,7,0x36a2040ca881026a20408a881012a20401a881002a2040⟩
  | true, false, 2 => ⟨25,6,0x3d6e1c1ab70e0b5b8704adc38156e1c06b70e0⟩
  | true, false, 3 => ⟨24,3,0xe91931a91931291931⟩
  | true, false, 4 => ⟨23,2,0x37d7edafafdb⟩
  | true, false, 5 => ⟨22,1,0x20a049⟩
  | true, false, 6 => ⟨21,1,0x11b0ff⟩
  | true, false, 7 => ⟨20,1,0xa9901⟩
  | true, false, 8 => ⟨19,1,0x2ef82⟩
  | true, false, 9 => ⟨18,1,0x220c6⟩
  | true, false, 10 => ⟨17,1,0x1716a⟩
  | true, false, 11 => ⟨16,1,0x1b2b⟩
  | true, false, 12 => ⟨16,2,0xa9e829e8⟩
  | true, false, 13 => ⟨16,3,0xee2dae2d6e2d⟩
  | true, false, 14 => ⟨16,2,0xa3652365⟩
  | true, false, 15 => ⟨16,3,0xf53cb53c753c⟩
  | true, false, 16 => ⟨16,2,0x95c615c6⟩
  | true, false, 17 => ⟨16,3,0xf46ab46a346a⟩
  | true, false, 18 => ⟨16,4,0xd6aa96aa56aa16aa⟩
  | true, false, 19 => ⟨16,5,0xf2aad2aab2aa52aa32aa⟩
  | true, false, 20 => ⟨16,4,0xdeaa9eaa5eaa1eaa⟩
  | true, false, 21 => ⟨16,5,0xe2aac2aaa2aa42aa22aa⟩
  | true, false, 22 => ⟨16,6,0xf6aae6aab6aa76aa66aa36aa⟩
  | true, false, 23 => ⟨16,6,0xd2aabaaa92aa52aa3aaa12aa⟩
  | true, false, 24 => ⟨16,8,0xfeaadeaacaaabeaa8aaa5eaa4aaa3eaa⟩
  | true, false, 25 => ⟨16,7,0xfaaadaaac2aa82aa7aaa42aa02aa⟩
  | true, false, 26 => ⟨16,8,0xe6abc6ab8aab86ab66ab4aab0aab06ab⟩
  | true, false, 27 => ⟨16,32,0xfea8faa8eaa8e6a8e2a8dea8daa8d2a8caa8c2a8baa8aaa8a2a89aa892a88aa882a87aa86aa866a85ea852a84aa842a83aa836a82aa822a81aa812a80aa802a8⟩
  | true, true, 0 => ⟨27,17,0x7efafdff5f5fbfdbebf7f57d7efe6fafdfbdf5fbf6bebf7e57d7efc6fafdf85f5fbefbebf7db7d7efaafafdf35f5fbe2bebf7c37d7ef82fafdf⟩
  | true, true, 1 => ⟨26,8,0xe828102a0a0409828101a0a0404828100a0a040182810020a040⟩
  | true, true, 2 => ⟨25,4,0xf8d8706c6c3816361c071b0e0⟩
  | true, true, 3 => ⟨24,2,0x9a99311a9931⟩
  | true, true, 4 => ⟨23,2,0x3577edaaefdb⟩
  | true, true, 5 => ⟨22,1,0x2a2049⟩
  | true, true, 6 => ⟨21,1,0xb70ff⟩
  | true, true, 7 => ⟨20,1,0x91901⟩
  | true, true, 8 => ⟨19,1,0x7af82⟩
  | true, true, 9 => ⟨18,1,0xa0c6⟩
  | true, true, 10 => ⟨17,1,0x1b16a⟩
  | true, true, 11 => ⟨16,1,0x9b2b⟩
  | true, true, 12 => ⟨16,1,0xe9e8⟩
  | true, true, 13 => ⟨16,1,0x2e2d⟩
  | true, true, 14 => ⟨16,2,0xe3656365⟩
  | true, true, 15 => ⟨16,2,0xb53c353c⟩
  | true, true, 16 => ⟨16,3,0xd5c695c655c6⟩
  | true, true, 17 => ⟨16,3,0xf46ad46a546a⟩
  | true, true, 18 => ⟨16,3,0xd6aa56aa16aa⟩
  | true, true, 19 => ⟨16,4,0xd2aab2aa52aa32aa⟩
  | true, true, 20 => ⟨16,3,0xdeaa9eaa5eaa⟩
  | true, true, 21 => ⟨16,3,0xe2aac2aa42aa⟩
  | true, true, 22 => ⟨16,3,0xe6aa66aa36aa⟩
  | true, true, 23 => ⟨16,4,0xd2aabaaa52aa3aaa⟩
  | true, true, 24 => ⟨16,5,0xdeaacaaa8aaa5eaa4aaa⟩
  | true, true, 25 => ⟨16,5,0xfaaadaaac2aa7aaa42aa⟩
  | true, true, 26 => ⟨16,5,0xe6ab8aab66ab4aab0aab⟩
  | true, true, 27 => ⟨16,32,0xfea8faa8eaa8e6a8e2a8dea8daa8d2a8caa8c2a8baa8aaa8a2a89aa892a88aa882a87aa86aa866a85ea852a84aa842a83aa836a82aa822a81aa812a80aa802a8⟩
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
  | false, false, 14 => 0x8181
  | false, false, 15 => 0x204204020c100
  | false, false, 16 => 0x102060c3060a04200
  | false, false, 17 => 0x102060c3870c180040620281
  | false, false, 18 => 0x4081831020489001828b1410381
  | false, false, 19 => 0x102060c408142848900181080a2c5041008381
  | false, false, 20 => 0x102060c408142848900181080a2c5041008381
  | false, false, 21 => 0x102060c408142848900181080a2c5041008381
  | false, false, 22 => 0x204183081050a1a3458b022018a0a307061208380
  | false, false, 23 => 0x2041020c18387102068d1830007042428c1610605140c401
  | false, false, 24 => 0x2041830810387122468d1428087062c20c160c7051008300
  | false, false, 25 => 0x20410208102850c18387162c50a00181080828504120c381
  | false, false, 26 => 0x2041830c18408162c489021818a140c6040e08280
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
  | false, true, 14 => 0x81020c100
  | false, true, 15 => 0x204204020c100
  | false, true, 16 => 0x81060c2040808180
  | false, true, 17 => 0x60c0030210282
  | false, true, 18 => 0x81060c0030210282
  | false, true, 19 => 0x2041830e1c0850c08200
  | false, true, 20 => 0x81040820410200850418383
  | false, true, 21 => 0x204102060c2850214106061c404
  | false, true, 22 => 0x10208102851428108082c4830e04300
  | false, true, 23 => 0x102060c204102058b1a34006062420a1814381
  | false, true, 24 => 0x81060c2040a14408142870e022020b0a306861e1c482
  | false, true, 25 => 0x204183081028510204891c3878f022420c0a345831c184811408380
  | false, true, 26 => 0x2850e1c4081c3878f2850c992e5c2940e544161c78b083a34801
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
  | true, false, 14 => 0x204100
  | true, false, 15 => 0x204001
  | true, false, 16 => 0x408080
  | true, false, 17 => 0x408181
  | true, false, 18 => 0x204204020c100
  | true, false, 19 => 0x204102020c181
  | true, false, 20 => 0x204204020c100
  | true, false, 21 => 0x2041830210282
  | true, false, 22 => 0x81060c0030210282
  | true, false, 23 => 0x4081830e1c1060a04200
  | true, false, 24 => 0x8104081830a140840418201
  | true, false, 25 => 0x8104081830c18085061c200
  | true, false, 26 => 0xe1c68d3264b970e5471e240c801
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
  | true, true, 15 => 0x204100
  | true, true, 16 => 0x408001
  | true, true, 17 => 0x204082
  | true, true, 18 => 0x81020c100
  | true, true, 19 => 0x810008100
  | true, true, 20 => 0x408001
  | true, true, 21 => 0x204082
  | true, true, 22 => 0x8181
  | true, true, 23 => 0x2041020210180
  | true, true, 24 => 0x2041830008084
  | true, true, 25 => 0x204102000c104
  | true, true, 26 => 0x38732643951c78903
  | _, _, _ => 0

set_option maxRecDepth 9000
set_option maxHeartbeats 10000000

private theorem table : ∀ m v : Bool, ∀ i : Fin 27,
    Link (bridge1Cmd i.val) (rows m v i.val) (rows m v (i.val+1)) (signs m v i.val) := by
  intro m v
  cases m <;> cases v <;> decide +kernel

theorem proof : Gate bridge1 1 := by
  intro m v
  have a := verify (s:=rows m v) (key:=signs m v) (table m v)
  rw [show rows m v 0=slot m v by cases m <;> cases v <;> rfl,
    show rows m v 27=target (pick 1 m v) by cases m <;> cases v <;> rfl] at a
  exact a

end Bridge1
end Rule30.Quick.Seven.Library
