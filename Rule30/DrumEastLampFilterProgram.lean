import Rule30.DrumEastLampFilterCode

/-! Prepare the first order from the two startup bits. Each group then
displays the current set membership, takes the next literal input and
computes the next live state in the following mask's order. -/
namespace Rule30.DrumEast.Lamp.Branch.Filter
open Stream.Logic (pairTable allPairs)
open Mealy (calibrated calibratedState calibratedGate calibratedShow)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

def index (j : Nat) := 11*(j+1)
def first (m : Gate.Op) := pairTable (fun a b => permute m (a,b))

def start (m : Gate.Op) (i : Nat) : Nat × Bool :=
  if i<8 then (12,false) else ((Stream.Logic.op (first m) (i-8)).val,false)

def group (m n : Gate.Op) (f : Transition) (d : Bool) (i : Nat) :=
  if i=0 then header m else if i=1 then (32,d)
  else Double.code (adjust m n f) d (i-2)

def plan (ms : Masks) (fs : Tables) (s : Nat → Bool) : Program :=
  fun i => if i<11 then start (ms 0) i else
    let j := i/11-1
    group (ms j) (ms (j+1)) (fs j) (s j) (i%11)

def program (ms : Masks) (fs : Tables) (s : Nat → Bool) :=
  calibrated (silenced (plan ms fs s))

theorem gateVal (g : Gate.Op) : gate g.val=g := Fin.ext (Nat.mod_eq_of_lt g.isLt)

theorem startGate (g : Gate.Op) (q : Pair) :
    step g.val false q=(q.2,Gate.result g q.1 q.2) := by
  rw [step,write,if_pos g.isLt,gateVal]

variable (ms : Masks) (fs : Tables) (s : Nat → Bool) (a b : Bool) (tail : Row) (j : Nat)

theorem atSlot (i : Nat) (l : i<11) :
    plan ms fs s (index j+i)=group (ms j) (ms (j+1)) (fs j) (s j) i := by
  unfold index
  rw [plan,if_neg (by omega),show (11*(j+1)+i)/11-1=j by omega,
    show (11*(j+1)+i)%11=i by omega]

theorem display : plan ms fs s (index j)=header (ms j) := atSlot ms fs s j 0 (by decide)

theorem startPair :
    state (plan ms fs s) a b (index 0)=permute (ms 0) (a,b) := by
  let p := plan ms fs s
  have z (i : Nat) (l : i<8) : p i=(12,false) := by
    rw [show p=plan ms fs s by rfl,plan,if_pos (by omega),start,if_pos l]
  have swap (q : Pair) : step 12 false q=(q.2,q.1) := by
    rw [step,write,if_pos (by decide),show gate 12=12 by rfl,Gate.copy]
  have even (n : Nat) (l : n≤4) : state p a b (2*n)=(a,b) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,state,state,z (2*n+1) (by omega),z (2*n) (by omega),ih (by omega)]
      dsimp only
      rw [swap,swap]
  have h := even 4 (by decide)
  let k := first (ms 0)
  have u (i : Nat) (l : i<3) : p (8+i)=((Stream.Logic.op k i).val,false) := by
    rw [show p=plan ms fs s by rfl,plan,if_pos (by omega),start,
      if_neg (by omega),show 8+i-8=i by omega]
  change state p a b 11=_
  rw [state,state,state,h,u 0 (by decide),u 1 (by decide),u 2 (by decide)]
  dsimp only
  rw [startGate,startGate,startGate]
  exact allPairs (fun x y => permute (ms 0) (x,y)) a b

theorem trajectory :
    state (program ms fs s) a b (index j)=permute (ms j) (runState fs s a b j) := by
  rw [program,calibratedState,sameState]
  induction j with
  | zero => exact startPair ms fs s a b
  | succ j ih =>
    have c (i : Nat) (h : i<9) :
        plan ms fs s (index j+2+i)=Double.code (adjust (ms j) (ms (j+1)) (fs j)) (s j) i := by
      rw [Nat.add_assoc,atSlot ms fs s j (2+i) (by omega),group,if_neg (by omega),
        if_neg (by omega),show 2+i-2=i by omega]
    rw [show index (j+1)=index j+2+9 by unfold index;omega,Double.transition c,
      state,state,ih,display,atSlot ms fs s j 1 (by decide),runState]
    exact update _ _ _ _ _ _

theorem entry :
    silenced (plan ms fs s) (index j)=header (ms j) := by
  rw [silenced,if_pos (by unfold index;omega),display]

theorem parity : program ms fs s (index j+1)=(32,s j) := by
  rw [program,calibrated,silenced,if_neg (by unfold index;omega),atSlot ms fs s j 1 (by decide)]
  rfl

theorem literal : row (program ms fs s) a b tail (-161026-137940*(j:Int))=s j := by
  have h := Branch.literal (program ms fs s) a b tail (index j+1) (by rw [parity];dsimp;decide)
  rw [parity] at h
  unfold index at h
  exact Eq.trans (congrArg _ (by omega)) h

theorem xnor (p : Program) (i : Nat) : (calibrated p i).1=9 ↔ (p i).1=9 := by
  rw [calibrated,Mealy.tune]
  split
  · have h := Bool.toNat_le (xor (Stream.sign (Mealy.load p i)) (i%11!=0))
    dsimp only
    omega
  exact Iff.rfl

theorem restrict (i : Nat)
    (h : Mealy.visible (program ms fs s) i ∨ (program ms fs s i).1=6 ∨
      (program ms fs s i).1=9) : ∃j,i=index j := by
  rw [program,calibratedShow,calibratedGate,xnor] at h
  by_cases l : i%11=0
  · by_cases q : i=0
    · subst i
      change (16≤12 ∧ 12<18 ∧ 0%11=0) ∨ 12=6 ∨ 12=9 at h
      omega
    exact ⟨i/11-1,by unfold index;omega⟩
  rw [silenced,if_neg l] at h
  have g := silentGate (plan ms fs s i)
  exact False.elim (h.elim (fun u => l u.2.2) (fun u => u.elim g.1 g.2))

end Rule30.DrumEast.Lamp.Branch.Filter
