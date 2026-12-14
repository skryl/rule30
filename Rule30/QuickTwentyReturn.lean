import Rule30.QuickTwentyMarker

/-!
A low result cannot occur twice in a row on the first NAND of each
cycle. Seven-cell sets suffice to certify this fact, allowing a
fresh unrestricted cell at the right on every tick.
-/
namespace Rule30.Quick.Twenty
open Pace (Active result)

private def cover : Nat → Nat
  | 0 => 0x80000000800000008000000080000
  | 1 => 0x10000000100000001000000010000000
  | 2 => 0x80000000800000008000000080
  | 3 => 0x1000100000001000100000000000100
  | 4 => 0x20000000200020000000200020002000
  | 5 => 0x100010001000100000001000100010
  | 6 => 0x80808000008080008080000000808000
  | 7 => 0x10000000100010001000100010001
  | 8 => 0x1010001010000010101000001000001
  | 9 => 0x2002020020020002200002002002
  | 10 => 0x104014041040040004401004100004
  | 11 => 0x808404444080044080c0040440800040
  | 12 => 0x4410404000504050441040440050401
  | 13 => 0x46400446460404024240040406040402
  | 14 => 0x44404404440444044444440004044404
  | 15 => 0x44040444440404444040040444040444
  | 16 => 0x44400444440404444440040444040444
  | 17 => 0x44400444440404444440040404040444
  | 18 => 0x44400440440404444440040004040444
  | 19 => 0x44000440440404444400040004040444
  | 20 => 0x88000880880008888800080008000888
  | _ => 0

private abbrev Has (x t : Nat) := (cover t).testBit (x%128)=true

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem tests : ∀ t : Fin 20, ∀ x : Fin 256, Has x.val t.val →
    Has (Watched.tick (clock t.val) x.val) (t.val+1) := by decide +kernel

private theorem small {x y : Nat} (h : Agree x y 7) : x%128=y%128 := by
  apply Nat.eq_of_testBit_eq
  intro j
  change (x%2^7).testBit j=(y%2^7).testBit j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases a : j<7
  · rw [h j a]
  simp [a]

variable {x : Nat}

private theorem step (t : Nat) (p : t<20) (a : Has x t) :
    Has (Watched.tick (clock t) x) (t+1) := by
  let y := x%256
  have q : Agree x y 8 := Agree.truncate x 8
  have i := small (x:=x) (y:=y) (fun j l => q _ (by omega))
  have u := small (q.tick (n:=7) (clock t))
  unfold Has
  rw [u]
  exact tests ⟨t,p⟩ ⟨y,Nat.mod_lt _ (by decide)⟩ (by change Has y t;unfold Has;rw [←i];exact a)

private theorem cut (a : Active x) :
    Active (x%128) ∧ result (x%128)=result x := by
  have u : Agree x (x%128) 7 := Agree.truncate x 7
  have v := u.sweep (t:=1) (n:=6)
  unfold Active Ready enable result Pace.firstBit Pace.secondBit
  rw [←u 0 (by decide),←u 1 (by decide),←u 2 (by decide),
    ←v 2 (by decide),←v 3 (by decide)]
  exact ⟨a,rfl⟩

private theorem endpoint (a : Active x) :
    (result x=false → Has x 0) ∧ (Has x 20 → result x=true) := by
  have p : ∀ i : Fin 128, Active i.val →
      (result i.val=false → Has i.val 0) ∧ (Has i.val 20 → result i.val=true) := by
    decide +kernel
  have y := p ⟨x%128,Nat.mod_lt _ (by decide)⟩ (cut a).1
  simp only [Has,Nat.mod_mod,(cut a).2] at y
  exact y

theorem follows (a : Active x) (e : result x=false) : result (next x)=true := by
  have v (t : Nat) (l : t≤20) : Has (word x t) t := by
    induction t with
    | zero => exact (endpoint a).1 e
    | succ t ih => exact step t (by omega) (ih (by omega))
  exact (endpoint (reset a.1)).2 (v _ (by decide))

theorem recurring (h : Active x) (k : Nat) :
    ∃ j, k≤j ∧ j<k+2 ∧ (token false).fires (run (row x) (20*j+9)) := by
  cases e : result (round x k)
  · refine ⟨k+1,by omega,by omega,?_⟩
    rw [extra h,show (20*(k+1)+9)/20=k+1 by omega]
    exact ⟨by omega,follows (active h _) e⟩
  refine ⟨k,by omega,by omega,?_⟩
  rw [extra h,show (20*k+9)/20=k by omega]
  exact ⟨by omega,e⟩

end Rule30.Quick.Twenty
