import Rule30.QuickLibraryBraidEncoding
import Rule30.Cascade
import Rule30.Locality

/-!
All previously crossed records remain distinguishable. No present
slice needs any ray below it for recovery. On the original orbit each
finite strip is restored and read again at unboundedly many later
times. These are sufficient return times and need not be minimal.
-/
namespace Rule30.Quick.Seven.Library.Braid
open Packet

def Closed (x : Row) (j : Int) := ∀ z, j+31<z → x z=false

def interval (n : Nat) := 192*2^(32+274*n)

def visit (n m : Nat) := m*interval n

variable {x y : Row} {a : Bool} {j : Int} {s : Tape} {n k m : Nat}

theorem closed (a : Bool) (s : Tape) : Closed (row a s) 0 := blank a s

theorem Closed.ahead (h : Closed x j) (t : Nat) (z : Int) (hi : j+31<z) :
    run x t (z+↑t)=false := by
  have u := Cascade.ahead x (j+31) h t (j+31-z) (by omega)
  unfold Cascade.frame at u
  rw [show j+31+↑t-(j+31-z)=z+↑t by omega] at u
  exact u

theorem positive (n : Nat) : 0<interval n :=
  Nat.mul_pos (by decide) (Nat.two_pow_pos _)

private theorem shifted (h : Closed x j) (n v t : Nat) (z : Int) (lo : foot j n≤z) :
    run x (t+v*2^(32+274*n)) (z+↑(t+v*2^(32+274*n):Nat))=run x t (z+↑t) := by
  induction v with
  | zero => simp
  | succ v ih =>
    let r := 32+274*n
    have a := Cascade.prefix_period x (j+31) h r (t+v*2^r) (j+31-z)
      (by unfold foot at lo;unfold r;omega)
    unfold Cascade.frame at a
    rw [show j+31+↑(t+v*2^r+2^r:Nat)-(j+31-z)=z+↑(t+v*2^r+2^r:Nat) by omega,
      show j+31+↑(t+v*2^r:Nat)-(j+31-z)=z+↑(t+v*2^r:Nat) by omega] at a
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact a.trans ih

theorem Closed.repeat (h : Closed x j) (n m t : Nat) (z : Int) (lo : foot j n≤z) :
    run x (visit n m+t) (z+↑(visit n m+t:Nat))=run x t (z+↑t) := by
  rw [visit,interval,←Nat.mul_assoc,Nat.add_comm]
  exact shifted h n (m*192) t z lo

theorem Closed.restore (h : Closed x j) (n m : Nat) (z : Int) (lo : foot j n≤z) :
    run x (visit n m) (z+↑(visit n m))=x z := by
  simpa [run] using h.repeat n m 0 z lo

/-- Two different original strips cannot ever have the same entire
moving strip and header, even between complete returns. -/
theorem Closed.preserved (h : Closed x j) (g : Closed y j) (n t : Nat)
    (same : ∀ z, foot j n≤z → z≤j+31 → run x t (z+↑t)=run y t (z+↑t))
    (z : Int) (lo : foot j n≤z) : x z=y z := by
  have le : t≤visit n t := Nat.le_mul_of_pos_right _ (positive _)
  rw [←h.restore n t z lo,←g.restore n t z lo,
    show visit n t=t+(visit n t-t) by omega,run_add,run_add]
  apply light_cone
  intro i il _
  by_cases u : i-↑t≤j+31
  · have a := same (i-↑t) (by omega) u
    rwa [Int.sub_add_cancel] at a
  have a := h.ahead t (i-↑t) (by omega)
  have b := g.ahead t (i-↑t) (by omega)
  rw [Int.sub_add_cancel] at a b
  exact a.trans b.symm

theorem Loaded.replay (h : Loaded x j a s n) (g : Closed x j) (m : Nat) :
    Loaded (run x (visit n m)) (j+↑(visit n m)) a s n := by
  apply h.copy
  intro i lo _
  rw [show j+↑(visit n m)+i=j+i+↑(visit n m) by omega]
  exact g.restore n m _ (by unfold foot;omega)

theorem Loaded.sweep (h : Loaded x j a s n) (g : Closed x j) (m : Nat) (le : k≤n) :
    Live (run x (visit n m+time k)) (reader (j+↑(visit n m)) k)
      (control a s k) (skip s k) (n-k) := by
  rw [run_add]
  exact ((h.replay g m).scan le).1

theorem Loaded.reread (h : Loaded x j a s n) (g : Closed x j) (m : Nat) (lt : k<n) :
    let t := visit n m+12+192*k
    let p := j+↑(visit n m)+12-82*↑k
    let y := run x t
    y (p+7)=control a s k ∧ y (p-79)=(s k).1 ∧ y (p-11)=(s k).2 ∧
      run x (t+192) (p-82+7)=if y (p+7) then y (p-11) else y (p-79) := by
  have live := h.sweep g m (k:=k) (by omega)
  have d := raw (live.strip.head (by omega))
  rw [show skip s k 0=s k by rfl] at d
  simp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [show visit n m+12+192*k=visit n m+time k+1 by unfold time;omega,
        show j+↑(visit n m)+12-82*↑k=reader (j+↑(visit n m)) k+1 by unfold reader;omega]
    exact display live.address
  · rw [show visit n m+12+192*k=visit n m+time k+1 by unfold time;omega,
        show j+↑(visit n m)+12-82*↑k=reader (j+↑(visit n m)) k+1 by unfold reader;omega]
    exact d.1
  · rw [show visit n m+12+192*k=visit n m+time k+1 by unfold time;omega,
        show j+↑(visit n m)+12-82*↑k=reader (j+↑(visit n m)) k+1 by unfold reader;omega]
    exact d.2
  rw [show visit n m+12+192*k+192=visit n m+(204+192*k) by omega,
    show visit n m+12+192*k=visit n m+(12+192*k) by omega,run_add x (visit n m) (204+192*k),
    run_add x (visit n m) (12+192*k)]
  exact (h.replay g m).feedback lt

end Rule30.Quick.Seven.Library.Braid
