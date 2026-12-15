import Rule30.PortRemoteCone

/-!
Flip the NAND write immediately after tick 14 in a separate orbit.
The rightmost difference follows the write up to the second read.
One additional cell on its left is needed for the answer. Its return
uses the period of the modified near word.
-/
namespace Rule30.PortWrite.Remote
open Packet

def toggle (x : Row) (p : Int) : Row :=
  fun i => if i=p then !x i else x i

theorem toggle_edge (x : Row) (p : Int) (t : Nat) :
    run (toggle x p) t (p+t) = !run x t (p+t) ∧
    ∀ i>p+t, run (toggle x p) t i=run x t i := by
  induction t with
  | zero => simp [run,toggle];intro i h;exact fun e => by omega
  | succ t ih =>
    constructor
    · rw [run,run,step,step,show p+↑(t+1:Nat)-1=p+t by omega,
          ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      simp [localRule]
    intro i hi
    rw [run,run,step,step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]

private theorem toggle_one {x : Row} {p : Int} {m w : Nat} (h : Has x p m w) :
    Has (toggle x (p+1)) p m (w ^^^ 2) := by
  intro i hi
  rw [Nat.testBit_xor,h i hi,toggle]
  have e : (2:Nat).testBit i=decide (i=1) := by
    rw [show 2 = (2:Nat)^1 by decide, Nat.testBit_two_pow]
    simp [eq_comm]
  rw [e]
  by_cases one : i=1
  · simp [one]
  simp [one, show p+↑i≠p+1 by omega]

variable {x : Row} {n : Nat} {c d : Bool}

/-- The edited row, before taking any further steps. -/
def edit (x : Row) := toggle (run x 14) (-1)

theorem edit_only (x : Row) (i : Int) :
    edit x i = if i = -1 then !run x 14 i else run x 14 i := rfl

theorem Layout.edited_left (h : Layout x n false false c d) (hn : Delay n) :
    run (edit x) n (n-2) = run x (n+14) (n-2) := by
  have a : Has (run x 14) (-2) (1+2*n) (evolve (source false false) 14) :=
    h.launch.after 14 (by omega)
  have b : Has (edit x) (-2) (1+2*n) (evolve (source false false) 14 ^^^ 2) :=
    toggle_one a
  have m := a.after (m:=1) n (by omega) 0 (by decide)
  have p := b.after (m:=1) n (by omega) 0 (by decide)
  rw [hn.edit_returns, Nat.testBit_xor, show (2:Nat).testBit 0=false by decide,
      Bool.xor_false, show (-2:Int)+n+↑(0:Nat)=n-2 by omega] at p
  rw [← run_add,show 14+n=n+14 by omega,show (-2:Int)+n+↑(0:Nat)=n-2 by omega] at m
  rw [hn.source_returns] at m
  exact p.symm.trans m

/-- One isolated difference throughout the entire remaining output cone. -/
theorem Layout.edited_cone (h : Layout x n false false c d) (hn : Delay n) :
    Has (run (edit x) n) (n-2) 47 (evolve (meeting false false c d) 14 ^^^ 2) := by
  have e := toggle_one (h.second hn)
  have diff := toggle_edge (run x 14) (-1) n
  rw [← run_add,show 14+n=n+14 by omega,show (-1:Int)+n=n-2+1 by omega] at diff
  intro i hi
  rw [e i hi,toggle]
  by_cases lo : i=0
  · subst i
    rw [Int.natCast_zero,Int.add_zero,if_neg (by omega),h.edited_left hn]
  by_cases eq : i=1
  · subst i
    rw [Int.natCast_one,if_pos rfl]
    exact diff.1.symm
  rw [if_neg (by omega)]
  exact (diff.2 _ (by omega)).symm

theorem Layout.intervention (h : Layout x n false false c d) (hn : Delay n) :
    run x (n+37) (n+21) = c ∧ run (edit x) (n+23) (n+21) = d := by
  have e := (h.edited_cone hn).after (m:=1) 23 (by decide) 0 (by decide)
  rw [← run_add,show (n:Int)-2+↑(23:Nat)+↑(0:Nat)=n+21 by omega] at e
  exact ⟨h.read hn, e.symm.trans (edited_table c d)⟩

/-- The edited orbit has the same trigger on the receiver. -/
theorem trigger_unchanged (x : Row) (n t : Nat) (ht : t≤n) :
    run (edit x) t (n+21) = run x (14+t) (n+21) := by
  rw [run_add]
  exact (toggle_edge (run x 14) (-1) t).2 _ (by omega)

end Rule30.PortWrite.Remote
