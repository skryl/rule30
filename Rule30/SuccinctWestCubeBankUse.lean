import Rule30.SuccinctWestCubeBankRead
import Rule30.SuccinctWestCubeScan

/-! Every later change is sensitive to the actual target at the fixed
station. Selecting a member of the schedule is an external readout.
The 256 operations occur in the same order without any interventions. -/
namespace Rule30.Succinct.West.Wave.Cube.Four.Bank
set_option Elab.async false
set_option maxHeartbeats 3200000

variable {x y : Row} {o : Int} {k : Nat} {u v e q : Bool}

theorem xorTip (t : Nat) (h : ∀i : Int,o<i → i≤o+2*↑t → y i=x i) :
    run y t (o+↑t)=(y o ^^ x o ^^ run x t (o+↑t)) := by
  induction t with
  | zero => simp [Rule30.run,Bool.xor_assoc]
  | succ t ih =>
    have a := ih (fun i l b => h i l (by omega))
    have b (i : Int) (l : o+↑t<i) (r : i≤o+↑t+2) :
        run y t i=run x t i := light_cone (fun j m n => h j (by omega) (by omega))
    rw [Rule30.run,Rule30.run,step,step,show o+↑(t+1:Nat)-1=o+↑t by omega,
      a,b _ (by omega) (by omega),b _ (by omega) (by omega)]
    simp [localRule,Bool.xor_assoc]

attribute [local irreducible] Rule30.run

theorem sensitive (h : Ready x (8*k) u v e q) (m : Nat) (f : Fin 256)
    (a : ∀i : Int,5<i → i≤5+2*↑(waitFor m f) → y i=run x (date (8*k)+12) i) :
    run y (waitFor m f) (5+↑(waitFor m f))=(y 5 ^^ output f u v e) := by
  have r := bank h m f
  rw [run_add x (date (8*k)+12)] at r
  rw [xorTip _ a,r]
  simp [Bool.xor_assoc]

theorem restoreTarget (h : Ready x (8*k) u v e q) (m : Nat) :
    run x (date (8*k)+12+(137216*m+82)) (5+↑(137216*m+82:Nat))=q := by
  have p : delay 128=82 ∧ ∀u v e,output 128 u v e=(u && v && e) := by decide +kernel
  have a := bank h m 128
  rw [waitFor,p.1,p.2,flip h] at a
  simpa [Bool.xor_assoc] using a

theorem fromFirst (k : Nat) (a b : List Op) (p : Op) (e : ∀r∈a,r.full=true)
    (m : Nat) (f : Fin 256) :
    let x := lay k (a++p::b)
    let t := date (8*(k+a.length))
    run x (t+12+waitFor m f) (5+↑(waitFor m f))=(p.target ^^ output f p.u p.v p.e) := by
  rw [skipAll k _ _ e]
  have h := ready (k+a.length) p b
  have g := bank h m f
  rw [flip h] at g
  exact g

end Rule30.Succinct.West.Wave.Cube.Four.Bank
