import Rule30.WatchHeadCascadeMeter

/-!
Recover the amounts from a single finite window. A filter of fixed
radius 11 at the gate or 1 immediately after the write exposes the
two unary lengths. Any search radius that contains both markers is
enough. The observer needs no execution history or data parameters.
-/
namespace Rule30.HeadCascade
open HeadBalances (seek)
open HeadCompare (Fields)

def observe (v : Row) (o : Int) (r h : Nat) : Nat × Nat :=
  let w := run v h
  let u := (seek w 1 o r-o).toNat/2048
  let d := (o-seek w (-1) o r).toNat/2048
  let j := right o u-↑h
  balances u d (v (j+1)) (v (j+2))

structure Encoded (v : Row) (o : Int) (u d : Nat) (x y k : Bool) (h : Nat) : Prop where
  fields : Fields v (right o u-↑h) x y true
  meter : Meter (run v h) o u d k
  beacon : ∃ i : Nat, i<4 ∧ run v h (right o u+i)=true

private theorem findLow {w : Row} {l : Int} (e : w l=true) (r : Nat) (j : Int)
    (a : l≤j) (b : j≤l+r) (z : ∀ i, l<i → i≤j → w i=false) :
    seek w (-1) j r=l := by
  induction r generalizing j with
  | zero => rw [seek];omega
  | succ r ih =>
    rw [seek]
    by_cases d : l=j
    · rw [←d,e,if_pos rfl]
    rw [z _ (by omega) (by omega),if_neg (by decide)]
    exact ih _ (by omega) (by omega) (fun i l u => z i l (by omega))

private theorem high {w : Row} {l k : Int} (e : w k=true) (r : Nat) (j : Int)
    (a : l≤k) (p : j≤k) (b : k≤j+r)
    (z : ∀ i, j≤i → i<l → w i=false) :
    l≤seek w 1 j r ∧ seek w 1 j r≤k := by
  induction r generalizing j with
  | zero => rw [seek];omega
  | succ r ih =>
    rw [seek]
    by_cases d : w j=true
    · rw [if_pos d]
      by_cases t : j<l
      · rw [z _ (by omega) t] at d; contradiction
      omega
    rw [if_neg d]
    have t : j≠k := fun h => d (h.symm ▸ e)
    exact ih _ (by omega) (by omega) (fun i l u => z i (by omega) u)

variable {v : Row} {o : Int} {u d : Nat} {x y k : Bool} {h : Nat}

theorem Encoded.decode (a : Encoded v o u d x y k h) (r : Nat)
    (enough : flight true u+3≤r) : observe v o r h=balances u d x y := by
  have b := a.meter.edge
  have l := findLow a.meter.leading r o (by omega)
    (by unfold left;unfold right at b;omega)
    (fun i g p => a.meter.gap i g (by omega))
  obtain ⟨i,hi,e⟩ := a.beacon
  have t := high (l:=right o u) e r o (by omega) (by omega)
    (by unfold right;omega) (fun j g p => a.meter.gap j (by omega) p)
  have up : (seek (run v h) 1 o r-o).toNat/2048=u := by
    unfold right flight at t
    simp only [base,if_true] at t
    omega
  have down : (o-left o d).toNat/2048=d := by
    simp [left,flight,base]
    omega
  rw [observe,up,l,down,a.fields.1,a.fields.2.1]

end Rule30.HeadCascade
