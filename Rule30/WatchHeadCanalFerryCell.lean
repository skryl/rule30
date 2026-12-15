import Rule30.WatchHeadCanalLatchMemory

/-! A westbound register that jogs three cells left in eleven ticks.
The next sample at the original moving address four ticks later
can be replaced, along with its entire upper suffix. -/
namespace Rule30.Cable.Ferry
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (walk)
open Dual.Guard (same move splitWord)

def plate := 0x4f5d7

set_option maxRecDepth 6200 in
set_option maxHeartbeats 4000000 in
theorem relay : ∀x : Fin 512, ∀b : Bool,
    walk (walk (plate+2^22*x.val) 4 % 2^22+2^22*b.toNat) 7 % 512 =
      19 + 256*(x.val%2) := by
  decide +kernel

theorem parity (x : Row) (i : Int) (n : Nat) : word x i (n+1)%2=(x i).toNat := by
  rw [word]
  cases x i <;> simp

theorem splice {x z : Row} {m : Int} (h : word x (m-22) 22=plate)
    (u : ∀i<m+4,z i=run x 4 i) :
    word (run z 7) (m-11) 9=19+256*(x m).toNat := by
  have t := relay ⟨word x m 9,short ..⟩ (z (m+4))
  have a : word z (m-18) 22=word (run x 4) (m-18) 22 :=
    same (fun i l r => u i (by omega))
  have c : word z (m+4) 1=(z (m+4)).toNat := by simp [word]
  rw [show m-11=m-18+↑(7:Nat) by omega,move _ _ 7 (w:=23) (by decide),splitWord _ _ 22 1,
    show m-18+↑(22:Nat)=m+4 by omega,c,a,show m-18=m-22+↑(4:Nat) by omega,
    move _ _ 4 (w:=31) (by decide),splitWord _ _ 22 9,h,show m-22+↑(22:Nat)=m by omega]
  simp only [parity x m 8] at t
  exact t

end Rule30.Cable.Ferry
