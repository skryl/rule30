import Rule30.ComplexityStridePacked

/-!
One 5,069-cell initial patch on a four-cell periodic supply. Each
two-tick step advances the phase modulo 32. The observer can distinguish
the phases using just the easternmost 17 sites of the moving interval.
-/
namespace Rule30.Complexity.Stride
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 8192

namespace Wide

def startWord : Nat :=
  0x16b5c78795fe56ab02d62a1b36652941212d04e03e75bb941feb02672dcda9398c4ce68554fd6ed41e0efab6c45027189adedf73e2b7cf3651be2835a3016434ec728bd0221982cd86b88b3c9349c215684e9777c66f82fd502ce2b8c3aa86a1f42bc030359d053c1c4dbcb0746e515dc2719e246a19fd06dd4d4c0d3f32154a98e353965b5f28f0c21a8af07028f259c0fcaa08e9bcbca5631737251d007d6022e352a95fe6742ef1c47d0b7921eaaaa75ca4cd460ca2e050a51baa9171f3c1eb73a65e247d957fc9d64964beef8273ae56a5e7d9acb8b5583de473cf413f4d053163c417725ec12bdfb40a31099b196a029525eaf3ecfa547539f5d87d8c03e139c00ed883eb8fe6c29d3c59df6664d44ea1d75908e1bfc13a1d4bf8b67f42475d9e152a86d56cecbd6d3fe923af8911a71a326d962b462e5c4d6ae73492f8c5ab9cf02b20835eab521a100a4697f6db48810f65c7c1a6102878835b3bc952379de25d63d2d949b147081f2e5411ad10096bbd631b6bf90e4a7a6329573ff4a78843d476ccedbb54e39b761b32aebd8f6f1efdb647f4837cff9585e1cb7b85a4a4e8f27a5aad19fcaa0bad85f087c28d26edbc684205808f4d7c25a954893247844a063d1aad5b8c2a76c1eddf7296f49a9862341f968fe0836a4c489391944faa02883748aa8288f3fb53631a1ad642dd2ea8d948aec64bc24f286ca15518a5d5b29947b0d0238717897f01530c878027b100738509564bb5579ee20de81c4c86479fa5c7718f6af1cc83f36816a727cb5057dd6b9f67e1ac49b46d49f28aa3c7d44261165f09dc258819f94918d8b1b094c0bff904050cfb1ac3da4a93b0984df436d526ce8c76bd7d746e6fb11a324143e0daea8c07e85d

def list (x : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => x :: list (Packed.update (Packed.input x 5069) % (2^5069)) n

def wide : Bank := ⟨5069,32,list startWord 32⟩

theorem cycle : wide.PackedCycle := by
  unfold Bank.PackedCycle
  decide +kernel

theorem opposed (j : Nat) :
    wide.word (j+16)=wide.word j ^^^ (if j%2=0 then 2 else 1) := by
  have h := (by decide +kernel : ∀r : Fin 32,
    wide.word (r.val+16)=wide.word r.val ^^^ (if r.val%2=0 then 2 else 1))
    ⟨j%32,by omega⟩
  change wide.word (j%32+16)=wide.word (j%32) ^^^ (if (j%32)%2=0 then 2 else 1) at h
  rw [show (j%32)%2=j%2 by omega] at h
  unfold Bank.word at h ⊢
  change (wide.words[(j%32+16)%32]?).getD _ = (wide.words[j%32%32]?).getD _ ^^^ _ at h
  rw [Nat.mod_add_mod,Nat.mod_mod] at h
  exact h

theorem separated : ∀j k : Fin 32,
    wide.word j.val % 131072 = wide.word k.val % 131072 → j=k := by
  decide +kernel

theorem visible (j k : Nat) :
    (∀i<17, wide.bits j i=wide.bits k i) ↔ j%32=k%32 := by
  constructor
  · intro h
    have q : wide.word j % 2^17 = wide.word k % 2^17 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases l : i<17
      · simp only [decide_eq_true l,Bool.true_and]
        exact h i l
      simp only [decide_eq_false l,Bool.false_and]
    have v : wide.word (j%32) % 131072 = wide.word (k%32) % 131072 := by
      change wide.word (j%wide.period) % _ = wide.word (k%wide.period) % _
      unfold Bank.word
      rw [Nat.mod_mod,Nat.mod_mod]
      exact q
    exact congrArg Fin.val (separated ⟨j%32,by omega⟩ ⟨k%32,by omega⟩ v)
  · intro h i _
    change ((wide.words[j%32]?).getD 0).testBit i=((wide.words[k%32]?).getD 0).testBit i
    rw [h]

theorem physical {x : Row} {u : Int} {j : Nat}
    (h : loaded x u 5069 (wide.bits j)) (t : Nat) :
    loaded (run x (2*t)) (u-t) 5069 (wide.bits (j+t)) :=
  Bank.runPacked cycle (by decide) h t

theorem read (j k t : Nat) :
    (∀i<17, run (seed 5069 (wide.bits j)) (2*t) (0-t-↑(i:Nat))=wide.bits k i) ↔
      (j+t)%32=k%32 := by
  have h := physical (start _ (wide.bits j)) t
  rw [←visible]
  have v (i : Nat) (l : i<17) :
      run (seed 5069 (wide.bits j)) (2*t) (0-t-↑i)=wide.bits (j+t) i := by
    rw [h,extend,if_pos (by omega)]
  exact ⟨fun q i l => (v i l).symm.trans (q i l),fun q i l => (v i l).trans (q i l)⟩

end Wide
end Rule30.Complexity.Stride
