import Rule30.CouplerTriadRelay
import Rule30.CompassQueueFlareShield

/-! A twelve-bit eastern guard admits arbitrary traffic beyond
it. Its closed nine-cell invariant protects the 001 input forever. -/
namespace Rule30.Coupler.Triad
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge Field field locate)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)


def guard : Nat → Nat
  | 0 => 0x4028440040206504402844104020404044284410402045040020441840604460402844004020450440284410402040444028441000204500402844184020444
  | 1 => 0x44028440040002444402840104020444044284010402044004020441840404420402840004000040440284010402044444028401040204400400040184000440
  | 2 => 0x4020440040006404002044104020404040204000402044000020441040604020402040004000440400204410402040440020441000204400400044104000444
  | 3 => 0x4020400040000404402040004020004040204000400044000000440040004420402040004000040440204000402000444020400000004400400040004000440
  | 4 => 0x4000440000000400000040004000404040004000000044000000440040004000400040000000040000004000400040400000400000004400000040004000440
  | 5 => 0x8000800080000800000080008000000080008000800008000000800080008000800080008000080000008000800000000000800000000800800080008000880
  | 6 => 0x40200000000000004020002040000000402000000020000000200020002000004020000000000000402000204000000040200000002000000020002000200
  | 7 => 0x40004000000000000000400040000000400040000000000000004000400000004000400000000000000040004000000000004000000000000000400040000000
  | 8 => 0x202000080020a0002020000800202020202000080020a0000020000800a02028202000080020a000202000080020202020200008002020000020000800202028
  | 9 => 0x100000001010000011000000101010001100000010100000100000001010100010000000101000001100000010101000110000001010000010000000101010
  | 10 => 0x800200008080000080020002808000808000000080800008800200028080000080000000808000008002000280800000800200008080000080020000808200
  | _ => 0

set_option maxHeartbeats 3000000 in
private theorem table : ∀t : Fin 11,
    Fixed 9 (96+39*↑t.val) (guard t.val) (guard ((t.val+1)%11)) := by decide +kernel

def Covered (x : Row) (a : Int) := word x (a+3) 12=1361 ∨ word x (a+3) 12=2257

variable {x : Row} {a i : Int} {k : Nat}

theorem extend (h : Ready x a) (c : Clear x a) (l : Covered x a) :
    Band x (a+10) 96 9 (guard 0) := by
  have q : ∀w : Nat,w=1361 ∨ w=2257 →
      (∀j : Fin 7,w.testBit j.val=bit (89+↑j.val)) ∧
      ((w >>> 7)=10 ∨ (w >>> 7)=17) := by
    intro w r
    rcases r with rfl|rfl <;> decide +kernel
  obtain ⟨u,v⟩ := q (word x (a+3) 12) l
  constructor
  · intro i r
    by_cases y : i<a
    · rw [h _ y];congr 1;omega
    by_cases y₁ : i<a+3
    · have z : ∀j : Fin 3,(4:Nat).testBit j.val=bit (86+↑j.val) := by decide +kernel
      have g := z ⟨(i-a).toNat,by omega⟩
      dsimp only at g
      rw [←show word x a 3=4 from c,word_bit _ _ (by omega),
        show a+↑(i-a).toNat=i by omega] at g
      rw [g];congr 1;omega
    have g := u ⟨(i-a-3).toNat,by omega⟩
    dsimp only at g
    rw [word_bit _ _ (by omega),show a+3+↑(i-a-3).toNat=i by omega] at g
    rw [g];congr 1;omega
  have j : word x (a+3) 12 >>> 7=word x (a+10) 5 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_shiftRight]
    by_cases g : k<5
    · rw [word_bit _ _ (by omega),word_bit _ _ g];congr 1;omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
        (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [j,←Port.shrink x (a+10) 9 5 (by decide)] at v
  have d : ∀w : Fin 512,w.val%32=10 ∨ w.val%32=17 → (guard 0).testBit w.val=true :=
    by decide +kernel
  exact d ⟨word x (a+10) 9,short ..⟩ v

theorem guards (h : Ready x a) (c : Clear x a) (l : Covered x a) (t : Nat) :
    Band (run x t) (a+10) (96+39*↑(t%11)) 9 (guard (t%11)) := by
  induction t with
  | zero => exact extend h c l
  | succ t ih =>
    have z := ih.next (fixed (by decide) (table ⟨t%11,by omega⟩))
    dsimp only at z
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show (t%11+1)%11=(t+1)%11 by omega] at z
    apply z.phase;omega

theorem silent (h : Ready x a) (c : Clear x a) (l : Covered x a) (k : Nat) : ¬High x a k := by
  rw [High,(guards h c l _).1 _ (by omega),same (j:=33) (by omega)]
  decide

end Rule30.Coupler.Triad
