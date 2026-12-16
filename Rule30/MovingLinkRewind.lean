import Rule30.Packet

/-! Recover a necessary earlier cell from a later finite window.
Each backward tick tries both unknown eastern bits independently.
Only the common prefix survives. -/
namespace Rule30.MovingLink.Rewind
open Packet Plan.Packed

def undo : Nat → Nat → Bool → Bool → Nat
  | 0,_,b,c => join 1 1 b.toNat c.toNat
  | n+1,z,b,c =>
      let y := undo n (z >>> 1) b c
      join 1 1 (localRule (z.testBit 0) (y.testBit 0) (y.testBit 1)).toNat y

private theorem single (x : Row) (d : Int) : Has x d 1 (x d).toNat := by
  intro i l
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x d <;> decide

variable {x : Row} {d : Int} {n z : Nat}

theorem invert (h : Has (step x) (d+1) n z) :
    Has x d (n+2) (undo n z (x (d+↑n)) (x (d+↑n+1))) := by
  induction n generalizing d z with
  | zero =>
    rw [undo,Int.natCast_zero,Int.add_zero]
    exact (single x d).append (single x (d+1))
  | succ n ih =>
    have r : Has (step x) (d+1+1) n (z >>> 1) := by
      intro i l
      rw [Nat.testBit_shiftRight,h _ (by omega)]
      congr 1
      omega
    have a := ih r
    rw [show d+1+↑n=d+↑(n+1:Nat) by omega] at a
    have u := a 0 (by omega)
    have v := a 1 (by omega)
    have w := h 0 (by omega)
    rw [Int.natCast_zero,Int.add_zero] at u w
    rw [Int.natCast_one] at v
    have cancel : ∀ i j k : Bool, localRule (localRule i j k) j k=i := by decide
    rw [undo,show n+1+2=1+(n+2) by omega]
    simp only [u,v,w,step,show d+1-1=d by omega,cancel]
    exact (single x d).append a

def last (n z : Nat) (v : Bool) :=
  decide (∀ b c : Bool, (undo n z b c).testBit 0=v)

def cert (v : Bool) : Nat → Nat → List Nat → Bool
  | n,z,[] => last n z v
  | n,z,m::ms =>
      let y := undo n z false false >>> 1
      decide (m≤n+1 ∧ ∀ b c : Bool, agree m (undo n z b c >>> 1) y=true) &&
        cert v m y ms

theorem forced {v : Bool} {ms : List Nat} (g : cert v n z ms=true)
    (h : Has (run x (ms.length+1)) (d+1) n z) : x d=v := by
  induction ms generalizing n z with
  | nil =>
    rw [cert,last,decide_eq_true_eq] at g
    have a := invert (x:=x) h 0 (by omega)
    rw [Int.natCast_zero,Int.add_zero,g] at a
    exact a.symm
  | cons m ms ih =>
    simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at g
    apply ih g.2
    have a := invert (x:=run x (ms.length+1)) h
    let y := run x (ms.length+1)
    have f : Has y (d+1) (n+1) (undo n z (y (d+↑n)) (y (d+↑n+1)) >>> 1) := by
      intro i l
      rw [Nat.testBit_shiftRight,a _ (by omega)]
      congr 1
      omega
    exact f.replace g.1.1 (g.1.2 _ _)

end Rule30.MovingLink.Rewind
