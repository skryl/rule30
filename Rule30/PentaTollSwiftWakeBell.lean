import Rule30.GrowingGate
import Rule30.Center
import Rule30.Front

/-!
Stationary comparison of two adjacent pairs, eight cells apart.
Every disagreement with the spatial translate on or west of the
station forces a report there. The deadline is the distance to the
station. This applies to every Rule 30 row.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
open Carrier (ray)
set_option Elab.async false
set_option maxHeartbeats 1900000

def move (x : Row) (d : Int) : Row := fun i => x (i-d)
def mismatch (x : Row) (i : Int) := x i≠x (i-8)
def alarm (x : Row) (i : Int) := mismatch x i ∨ mismatch x (i-1)
def channels (x : Row) (i : Int) := (x i ^^ x (i-8),x (i-1) ^^ x (i-1-8))
def invert (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i

variable {x : Row} {i j : Int} {s t : Nat}

theorem shift (x : Row) (d : Int) (t : Nat) (i : Int) :
    run (move x d) t i=run x t (i-d) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show i-1-d=i-d-1 by omega,show i+1-d=i-d+1 by omega]

theorem moved (x : Row) (d : Int) (t : Nat) (i : Int) :
    alarm (run (move x d) t) i ↔ alarm (run x t) (i-d) := by
  simp only [alarm,mismatch,shift,show i-8-d=i-d-8 by omega,show i-1-d=i-d-1 by omega,
    show i-1-8-d=i-d-1-8 by omega]

theorem mismatchAt (x : Row) (t : Nat) (j : Int) :
    mismatch (run x t) (j-↑t) ↔ ray x t j≠ray x t (j-8) := by
  rw [mismatch,ray,ray,show j-↑t-8=j-8-↑t by omega]

theorem report (v : mismatch x j) (l : j≤i) :
    ∃ u,u≤(i-j).toNat ∧ alarm (run x u) i := by
  by_cases h : j=i
  · rw [h] at v
    exact ⟨0,by omega,.inl v⟩
  apply Classical.byContradiction
  intro no
  have same (u : Nat) (l : u≤(i-1-j).toNat) :
      run x u i=run (move x 8) u i ∧ run x u (i-1)=run (move x 8) u (i-1) := by
    rw [shift,shift]
    constructor
    · exact Classical.byContradiction (fun d => no ⟨u,by omega,.inl d⟩)
    exact Classical.byContradiction (fun d => no ⟨u,by omega,.inr d⟩)
  have g := Center.recover same
  rw [show i-1-↑(i-1-j).toNat=j by omega] at g
  exact v g

theorem forced (v : ray x t j≠ray x t (j-8)) (l : j-↑t≤i) :
    ∃ u,t≤u ∧ u≤t+(i-(j-↑t)).toNat ∧ alarm (run x u) i := by
  obtain ⟨a,b,g⟩ := report ((mismatchAt x t j).mpr v) l
  exact ⟨t+a,by omega,by omega,by rw [run_add];exact g⟩

theorem recurring (v : ZeroReturn.Defect x j 8) (i : Int) (lo : Nat) :
    ∃ u,lo≤u ∧ alarm (run x u) i := by
  obtain ⟨t,a,g⟩ := v 1 (by decide) (lo+(j-i).toNat)
  rw [Nat.one_mul,show (↑(8:Nat):Int)=8 by decide] at g
  obtain ⟨u,l,_,f⟩ := forced (i:=i) g (by omega)
  exact ⟨u,by omega,f⟩

theorem single (x : Row) (j : Int) :
    Rightmost (invert x j) x j ∧ ∀ i,i≠j → invert x j i=x i := by
  simp [Rightmost,invert]
  intro i l
  intro eq
  omega

theorem changes (x : Row) (l : j≤i-9) :
    let t := (i-9-j).toNat
    let p := channels (run x t) i
    channels (run (invert x j) t) i=(p.1,!p.2) := by
  let t := (i-9-j).toNat
  have g := (single x j).1.after t
  rw [show j+↑t=i-1-8 by unfold t;omega] at g
  let y := run x t
  have f : run (invert x j) t (i-1-8)=(!y (i-1-8)) :=
    (show ∀ a b : Bool,a≠b → a=(!b) by decide) _ _ g.1
  change channels (run (invert x j) t) i=((channels y i).1,!(channels y i).2)
  rw [channels,channels,g.2 i (by omega),g.2 (i-8) (by omega),g.2 (i-1) (by omega),f]
  change (y i ^^ y (i-8), y (i-1) ^^ !y (i-1-8))=(_,!(y (i-1) ^^ y (i-1-8)))
  cases y (i-1) <;> cases y (i-1-8) <;> rfl

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
