import Rule30.TwoSixChainRead

/-!
After any number of stages, one local edit redirects all remaining
outputs. The observations use absolute physical time after the edit.
-/
namespace Rule30.Two.Six.Chain
open Ruler
open Cell (Job)
variable {x : Row} {j : Int} {n k i : Nat} {v : Bus}

def skip (v : Bus) (k : Nat) : Bus := fun i => v (k+i)

theorem Ready.suffix (h : Ready x j v n) (l : k≤n) :
    Ready (stage x k) (addr j k) (skip v k) (n-k) := by
  induction k generalizing x j n v with
  | zero =>
    have e : skip v 0=v := by funext i;simp [skip]
    simpa [stage,addr,Ruler.origin,e]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e : skip v (k+1)=skip (tail v) k := by
        funext i
        rw [skip,skip,tail,show k+1+i=k+i+1 by omega]
      rw [(move x j k).1,(move x j k).2,e,Nat.succ_sub_succ_eq_sub]
      exact ih h.step.2 (by omega)

theorem Ready.intervene (h : Ready x j v n) (l : k+i<n) (b : Bool) :
    read (replace (stage x k) (addr j k) b) (addr j k) i=pick (v (k+i)) b :=
  (h.suffix (show k≤n by omega)).other b (by omega)

def time (k : Nat) := 1+8*k
def position (j : Int) (k : Nat) := j+1-8*k

def alternate (x : Row) (j : Int) (k : Nat) (b : Bool) :=
  replace (run x (time k)) (position j k) b

theorem sole (x : Row) (j : Int) (k : Nat) (b : Bool) (r : Int) (u : r≠position j k) :
    alternate x j k b r=run x (time k) r := if_neg u

theorem handoff {m : Nat} (z : Job m) (j : Int) (k : Nat) (l : k≤size z) :
    run (start z j) (time k) (position j k)=z.answer := by
  obtain ⟨a,b⟩ := physical z j
  have e := a.choice l
  rw [command,stage,← add,frame,
    show addr j k+↑(1+8*k:Nat)=position j k by unfold addr position;omega] at e
  exact e.trans b

theorem redirect {m : Nat} (z : Job m) (j : Int) (k i : Nat) (a : k+i<size z) (b : Bool) :
    run (alternate (start z j) j k b) (8*(i+1)) (position j (k+i+1)+4)=pick (bus z (k+i)) b := by
  have h := (physical z j).1.intervene a b
  let y := replace (stage (frame (start z j) 1) k) (addr j k) b
  have same (r : Int) : alternate (start z j) j k b (↑(time k)+r)=y r := by
    have g : ↑(time k)+r=position j k ↔ r=addr j k := by unfold time position addr;omega
    rw [alternate,replace,show y r=(if r=addr j k then b else stage (frame (start z j) 1) k r)
      from rfl,stage,← add,frame]
    simp only [g]
    rw [Int.add_comm]
    rfl
  have u := Tile.cone (alternate (start z j) j k b) y (time k)
    (addr (addr j k) (i+1)+4+↑(8*(i+1):Nat)) (8*(i+1)) (fun r _ _ => same r)
  rw [show position j (k+i+1)+4=↑(time k)+(addr (addr j k) (i+1)+4+↑(8*(i+1):Nat))
    by unfold position addr time;omega,u]
  exact h

end Rule30.Two.Six.Chain
