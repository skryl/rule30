import Rule30.NandControl

/-!
For a low selector and a low right preload, either stored
output can be changed independently at the first write. The
third sweep receives both values on adjacent rays and XORs
them onto the original left ray. A change to the right output
alone also leaves the entire active packet interface intact.
-/
namespace Rule30.NandPair.Sweep.Relay
open Packet Stride NandPair.Cert
open Forward (put)
open Forward.Cert (edit edited)
open Pulse (cell)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def input (d : Data) (y : Bool) := t160 d (y,false) false false false
def altered (d : Data) (y u v : Bool) := edit (edit (input d y) 681 u) 708 v
def after (d : Data) (y u v : Bool) := evolve (altered d y u v) 19
def p19 := parse "3333331"
def p152 := [false,false] ++ List.replicate 50 true

theorem lengths : elapsed p19 = 19 ∧ elapsed p152 = 152 := by decide +kernel

theorem before (d : Data) (y : Bool) :
    checkSteps (input d y) 716 (k37 false) (t37 d (y,false) false false false)
      (p160 false false false) = true := by
  rcases d with ⟨a,b⟩
  decide +revert +kernel

theorem to19 (d : Data) (y u v : Bool) :
    checkSteps (after d y u v) 684 716 (altered d y u v) p19 = true ∧
    (after d y u v).testBit 681 = !u ∧
    (after d y u v).testBit 682 = v ∧
    (after d y u v).testBit 683 = false := by
  rcases d with ⟨a,b⟩
  decide +revert +kernel

theorem to152 (d : Data) (y v : Bool) :
    checkSteps (result d (y,false) false) 470 716 (edit (input d y) 708 v) p152 = true := by
  rcases d with ⟨a,b⟩
  decide +revert +kernel

variable {r : Row} {j : Int} {w : Program} {a : Int} {d : Data} {y : Bool}

theorem window (h : Ready r j false w) (z : (w 0).2 = false) :
    Has (run r 160) (j-772) 716 (input (w 1) (w 0).1) := by
  have q := strip37 h false false
  have e : w 0 = ((w 0).1,false) := Prod.ext rfl z
  have v := sound (show Has (at37 r j false false) (j-895) (k37 false)
      (t37 (w 1) ((w 0).1,false) false false false) by
    rw [← e];exact q) (before _ _)
  rw [(times false false false).2,unchanged37 h,unchanged10 h,← run_add,← run_add,
    show j-895+↑(123:Nat)=j-772 by omega] at v
  exact v

/-- The right output alone can be independently set to a new
value without changing the next register or any later packet. -/
theorem continue_right (h : Ready r j false w) (z : (w 0).2 = false) (v : Bool) :
    Ready (run (put (run r 160) (j-64) v) 152) (j-154) true (fun i => w (i+1)) := by
  have q := edited (window h z) 708 v
  rw [show j-772+↑(708:Nat)=j-64 by omega] at q
  have u := sound q (to152 _ _ _)
  rw [lengths.2,show j-772+↑(152:Nat)=j-620 by omega] at u
  have both := Has.split (n:=466) (m:=4) (a:=packet (w 1)) (b:=Forward.state true) u
  rw [show j-620+↑(466:Nat)=j-154 by omega] at both
  refine ⟨both.2,?_⟩
  intro k
  cases k with
  | zero =>
    rw [show reader.start (j-154) 0=j-620 by change j-154-(466:Int)*(0+1)=j-620;omega]
    exact both.1
  | succ k =>
    intro i hi
    have normal : Ready (run r 312) (j-154) true (fun k => w (k+1)) := by
      have eq := h.next valid
      rw [show j+↑reader.ticks-↑reader.width=j-154 by change j+(312:Int)-466=j-154;omega] at eq
      exact eq
    rw [normal.tape (k+1) i hi,show (312:Nat)=160+152 by decide,run_add]
    apply light_cone
    intro m _ upper
    change i < 466 at hi
    change m ≤ j-154-(466:Int)*(↑(k+1:Nat)+1)+↑i+↑(152:Nat) at upper
    exact (if_neg (by omega : m≠j-64)).symm

def setBoth (r : Row) (a : Int) (u v : Bool) :=
  put (put r a u) (a+27) v

theorem observed (h : Has r (a-681) 716 (input d y)) (u v : Bool) :
    let s := setBoth r a u v
    cell s 19 a = !u ∧ cell s 19 (a+1) = v ∧ cell s 19 (a+2) = false ∧
    cell s 20 a = ((!u) ^^ v) := by
  have q := edited (edited h 681 u) 708 v
  rw [show a-681+↑(681:Nat)=a by omega,show a-681+↑(708:Nat)=a+27 by omega] at q
  have c := to19 d y u v
  have g := sound q c.1
  rw [lengths.1] at g
  have k := c.2
  rw [g _ (by decide),g _ (by decide),g _ (by decide),
    show a-681+↑(19:Nat)+↑(681:Nat)=a+↑(19:Nat) by omega,
    show a-681+↑(19:Nat)+↑(682:Nat)=a+1+↑(19:Nat) by omega,
    show a-681+↑(19:Nat)+↑(683:Nat)=a+2+↑(19:Nat) by omega] at k
  change cell (setBoth r a u v) 19 a = !u ∧ cell (setBoth r a u v) 19 (a+1) = v ∧
    cell (setBoth r a u v) 19 (a+2) = false at k
  refine ⟨k.1,k.2.1,k.2.2,?_⟩
  rw [show (20:Nat)=19+1 by decide,Pulse.tick,k.1,k.2.1,k.2.2,Bool.or_false]

def modified (p : Program) (s : Bool) (i : Nat) (u v : Bool) :=
  setBoth (cell (seed p s) (clock i+160)) (left i) u v

theorem pair (p : Program) (s : Bool) {i : Nat} (x : eval p s i = false)
    (z : (p i).2 = false) (u v : Bool) :
    let q := modified p s i u v
    let a := left i
    q a = u ∧ q (right i) = v ∧
    cell q 19 a = !u ∧ cell q 19 (a+1) = v ∧ cell q 19 (a+2) = false ∧
    cell q 20 a = ((!u) ^^ v) := by
  have h := actual_ready p s i
  rw [x] at h
  have g := window h (by simpa)
  rw [← run_add,Nat.zero_add] at g
  have k : Has (cell (seed p s) (clock i+160)) (left i-681) 716
      (input (p (1+i)) (p i).1) := by
    intro j hj
    rw [cell,show left i-681+↑j+↑(clock i+160:Nat)=index i-772+↑j by
      unfold left clock index;omega]
    exact g _ hj
  refine ⟨?_,?_,observed k u v⟩
  · simp [modified,setBoth,put,show left i≠left i+27 by omega]
  simp [modified,setBoth,put,show right i=left i+27 by unfold left right;omega]

/-- The direct two-cell intervention is made once at the original
write. Every subsequent third sweep gets both changed values.
The output of its physical XOR is on the original left ray. -/
theorem repeated (p : Program) (s : Bool) {i n : Nat} (hi : i ≤ n)
    (x : eval p s i = false) (z : (p i).2 = false) (u v : Bool) :
    let q := modified p s i u v
    let a := left i
    let d := epoch n 2
    cell q d a = u ∧ cell q d (right i) = v ∧
    cell q (d+19) a = !u ∧ cell q (d+19) (a+1) = v ∧ cell q (d+19) (a+2) = false ∧
    cell q (d+20) a = ((!u) ^^ v) := by
  intro q a d
  have support : Pulse.Blank q (3:Nat) := by
    intro j hj
    have small : a+27 < j := by unfold a left;omega
    unfold q modified setBoth
    rw [put,if_neg (by omega),put,if_neg (by omega)]
    exact Pulse.front (blank p s) _ _ hj
  have ret (j : Int) (hj : a ≤ j) (t : Nat) : cell q (d+t) j = cell q t j := by
    have ge : -(↑(252+466*n:Nat):Int) ≤ j := by unfold a left at hj;omega
    have all (k : Nat) : cell q (t+k*period n) j = cell q t j := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul,← Nat.add_assoc,period,Pulse.periodic support _ _ _ ge]
        exact ih
    rw [show d+t=t+((3*n+2)*(312*(n+1)))*period n by
      unfold d epoch span;rw [Nat.mul_assoc (3*n+2)];omega]
    exact all _
  have old (j : Int) (hj : a ≤ j) : cell q d j = q j := by simpa using ret j hj 0
  rw [old _ (by omega),old (right i) (by unfold a left right;omega),
    ret _ (by omega),ret _ (by omega),ret _ (by omega),ret _ (by omega)]
  exact pair p s x z u v

end Rule30.NandPair.Sweep.Relay
