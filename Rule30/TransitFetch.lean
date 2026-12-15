import Rule30.TransitFetchBranch
import Rule30.TransitFetchCompact

/-!
Each visit to a comparison record issues an arbitrary number of
physical instructions before the next visit. The flag written at
the end of the scan chooses the entire instruction stream. The
controller and record are reused indefinitely on the original row.
-/
namespace Rule30.Transit.Fetch
open Ruler (frame)

variable {m l n w i j : Nat} (u v : Nat → Bool) (p q : Script)

/-- A finite seed on two blank tails. The two data bits are literal. -/
def install (m l n w : Nat) (a b : Bool) :=
  let r := compare m l u v p q
  r.seed (Spool.table r.length n) w a b

theorem program (a b : Bool) (pass : Nat)
    (k : w<2^n) (c : i<n) (g : j<l) (m : Nat) :
    let r := compare m l u v p q
    let s := Spool.table r.length n
    let x := install u v p q m l n w a b
    let t := r.date s pass i
    let y := frame x t
    let f := launch y (2*m) (-2)
    let op := select p q f j
    let z := frame x (t+r.tick j)
    let next := frame x (r.date s pass (i+1))
    (s.marker w i).fires y ∧ y (-2)=Job.selector a b w i ∧ r.Runs y ∧
    (f=true ↔ y (-2)=true ∧ ∀ h<m, u h=v h) ∧
    Port z (r.ray j) op ∧ Fired z (r.ray j) op ∧
    t+r.tick j+2<r.date s pass (i+1) ∧
    next (-2)=(y (-2) ^^ (a && w.testBit i)) ∧ Holds next r.bits r.length := by
  let r := compare m l u v p q
  let s := Spool.table r.length n
  let x := install u v p q m l n w a b
  let y := frame x (r.date s pass i)
  have bnd := r.recurring s pass a b k c
  have runs : r.Runs y := bnd.2.2.1
  have d := r.gate runs g
  have f : launch y (2*m) (-2)=r.flag (y (-2)) := runs.2.1
  refine ⟨bnd.1,bnd.2.1,runs,branch runs,?_,?_,r.early s pass c g,
    bnd.2.2.2.2.1,bnd.2.2.2.2.2⟩
  · rw [f,Ruler.add]
    exact d.1
  · rw [f,Ruler.add]
    exact d.2

end Rule30.Transit.Fetch
