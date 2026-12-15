import Rule30.TwoSixChain

/-!
An arbitrary stream of pairs with a single physical choice running
through it. The next block's inputs are already in place when the
previous block emits. A readout needs one site every eight ticks.
-/
namespace Rule30.Two.Six.Chain
open Ruler Rotor.Front
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade (aim)

def tail (v : Bus) : Bus := fun i => v (i+1)

def Ready (x : Row) (j : Int) (v : Bus) : Nat → Prop
  | 0 => True
  | n+1 => Block x (j-16) (v 0) ∧ Ready (frame x 8) (j-16) (tail v) n

def stage (x : Row) (i : Nat) := frame x (8*i)
def addr (j : Int) (i : Nat) := j-16*i
def command (x : Row) (j : Int) (i : Nat) := stage x i (addr j i)
def read (x : Row) (j : Int) (i : Nat) := stage x (i+1) (addr j (i+1)+4)

theorem move (x : Row) (j : Int) (i : Nat) :
    stage x (i+1)=stage (frame x 8) i ∧ addr j (i+1)=addr (j-16) i := by
  constructor
  · rw [stage,stage,show 8*(i+1)=8+8*i by omega,add]
  unfold addr;omega

variable {x : Row} {j : Int} {v : Bus} {i n : Nat}

theorem Ready.step (a : Ready x j v (n+1)) :
    frame x 8 (j-16)=x j ∧ Ready (frame x 8) (j-16) (tail v) n := by
  obtain ⟨h,t⟩ := a
  have b := h.run.2.1
  rw [Int.sub_add_cancel] at b
  exact ⟨b,t⟩

theorem Ready.choice (a : Ready x j v n) (l : i≤n) : command x j i=x j := by
  induction i generalizing x j n v with
  | zero => simp [command,stage,addr,Ruler.origin]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [command,(move x j i).1,(move x j i).2]
      exact (ih a.step.2 (by omega)).trans a.step.1

theorem Ready.block (a : Ready x j v n) (l : i<n) :
    Block (stage x i) (addr j (i+1)) (v i) := by
  induction i generalizing x j n v with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simpa [stage,addr,Ruler.origin] using (show Block x (j-16) (v 0) from a.1)
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [(move x j i).1,(move x j (i+1)).2]
      exact ih a.step.2 (by omega)

theorem Ready.selected (a : Ready x j v n) (l : i<n) : read x j i=pick (v i) (x j) := by
  have e := (a.block l).run.1
  rw [show addr j (i+1)+16=addr j i by unfold addr;omega] at e
  have b : stage x (i+1)=frame (stage x i) 8 := by rw [stage,stage,Nat.mul_succ,add]
  rw [read,b,e,← show command x j i=stage x i (addr j i) from rfl,a.choice (by omega)]

theorem Ready.physical (a : Ready x j v n) (l : i<n) :
    run x (8*(i+1)) (j-8*(i+1:Int)+4)=pick (v i) (x j) := by
  have h := a.selected l
  rw [read,stage,frame] at h
  exact (congrArg (run x (8*(i+1))) (show j-8*(i+1:Int)+4=addr j (i+1)+4+↑(8*(i+1):Nat)
    by unfold addr;omega)).trans h

def blank : Row := fun _ => false

def load (j : Int) (v : Bus) : Nat → Row
  | 0 => blank
  | n+1 =>
    let y : Row := fun i => if j-16≤i ∧ i<j then (word (v 0)).testBit (i-(j-16)).toNat else false
    aim y (load (j-16) (tail v) n) (j-16) 8 (16*n)

def Match (x y : Row) (j : Int) (n : Nat) := ∀ k, j-16*n≤k → k<j → x k=y k

theorem compiled (j : Int) (v : Bus) (n : Nat) (e : Match x (load j v n) j n)
    (g : x (j+1)=true) : Ready x j v n := by
  induction n generalizing x j v with
  | zero => trivial
  | succ n ih =>
    rw [load] at e
    have b : Block x (j-16) (v 0) := by
      refine ⟨?_,by rwa [show j-16+17=j+1 by omega]⟩
      intro k l
      rw [e _ (by omega) (by omega),aim.outside _ _ _ _ _ _ (by omega),
        if_pos (by omega),show (j-16+↑k-(j-16)).toNat=k by omega]
    refine ⟨b,ih _ _ ?_ b.run.2.2⟩
    intro k lo hi
    let y : Row := fun i => if j-16≤i ∧ i<j then (word (v 0)).testBit (i-(j-16)).toNat else false
    let z := aim y (load (j-16) (tail v) n) (j-16) 8 (16*n)
    have r : frame x 8 k=frame z 8 k := light_cone (fun t u w => e _ (by omega) (by omega))
    exact r.trans (aim.correct _ _ _ _ _ _ (by omega) hi)

end Rule30.Two.Six.Chain
