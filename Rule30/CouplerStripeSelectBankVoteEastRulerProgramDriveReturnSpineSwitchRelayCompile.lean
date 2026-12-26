import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayInstall

/-! An arbitrary list of independently chosen tables, in
three physical sites per table. Calibration evaluates
the moving suffix up to each launch. It does not supply
the answer as the next source. The polynomial flight
time below is separate from the calibration algorithm. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def load (x : Row) (j i : Int) (t n : Nat) : List Table → Row
  | [] => x
  | v::vs => load (assign x j i t n v) j i t (n+1) vs

structure Program (x y : Row) (j i : Int) (t n : Nat) (us : List Table) : Prop where
  east : Shared (site i n-1) y x
  west : ∀q,q<site i (n+us.length) → y q=x q
  spare : ∀k,y (site i k-1)=x (site i k-1)
  table : ∀k (h : k<us.length),entry y j i t (n+k)=us[k]

variable {x y : Row} {i j : Int} {t n : Nat} {u : Table} {us : List Table}

theorem Program.cons (v : Program (assign x j i t n u) y j i t (n+1) us) :
    Program x y j i t n (u::us) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q l
    exact (v.east _ (by unfold site at *;omega)).trans (eastern x j i t n u q l)
  · intro q l
    rw [List.length_cons,show n+(us.length+1)=n+1+us.length by omega] at l
    rw [v.west _ l,assign]
    exact outside _ _ _ _ _ (by unfold site at *;omega) (by unfold site at *;omega)
  · intro k
    rw [v.spare,assign]
    exact outside _ _ _ _ _ (by unfold site;omega) (by unfold site;omega)
  intro k l
  cases k with
  | zero =>
    rw [Nat.add_zero,entryEq v.east (by rw [siteNext];omega),assigned]
    rfl
  | succ k =>
    rw [show n+(k+1)=n+1+k by omega]
    exact v.table k (by simpa using l)

theorem compile (x : Row) (j i : Int) (t n : Nat) (us : List Table) :
    Program x (load x j i t n us) j i t n us := by
  induction us generalizing x n with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,
      fun _ l => False.elim (by simp at l)⟩
  | cons u us ih => rw [load];exact Program.cons (ih _ _)

theorem split (x : Row) (j i : Int) (t n : Nat) (us vs : List Table) :
    load x j i t n (us++vs)=load (load x j i t n us) j i t (n+us.length) vs := by
  induction us generalizing x n with
  | nil => rfl
  | cons u us ih =>
    rw [List.cons_append,load,ih,load,
      show n+(u::us).length=n+1+us.length by rw [List.length_cons];omega]

theorem independent (x : Row) (j i : Int) (t : Nat) (us vs : List Table) :
    let a := load x j i t 0 us
    let b := load x j i t 0 (us++vs)
    let n := us.length
    Shared (site i n-1) b a ∧ wait b j i t n=wait a j i t n ∧
    date b j i t (n+1)=date a j i t (n+1) ∧
    ∀k,k≤n → output b j i t k=output a j i t k := by
  have h := (compile (load x j i t 0 us) j i t us.length vs).east
  dsimp only
  rw [split,Nat.zero_add]
  refine ⟨h,waitEq h (by omega),?_,fun k l => sourceEq h (by unfold site;omega)⟩
  rw [dateNext,dateNext,dateEq h (by omega),waitEq h (by omega)]

theorem timeBound (x : Row) (j i : Int) (t n : Nat) :
    date x j i t n≤t+n*((j-i).toNat+3*n+2) := by
  induction n with
  | zero => simp [date]
  | succ n ih =>
    have d : wait x j i t n≤(j-site i n-1).toNat := Flow.searchBound ..
    unfold site at d
    have v := Nat.mul_le_mul_left n
      (show (j-i).toNat+3*n+2≤(j-i).toNat+3*(n+1)+2 by omega)
    rw [dateNext,Nat.succ_mul]
    omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
