import Rule30.BobbinRelayRailFifteenGrowthConditional
import Rule30.BobbinRelayRailFifteenGrowthRead

/-!
Two seeds differ at ray 23 alone. The same 1547-cell periodic
material accepts one extra pulse per record on one of the inputs.
A common sequence of single-site observations distinguishes them.
Each threshold sample uses one bit, with position and date fixed
by the record index. The observation site moves.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Shift
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

def header (b : Bool) : Tape :=
  (if b then 0x1dc9990bd9 else 0x1dc9190bd9 : Nat).testBit
def input (b : Bool) (s : Tape) := Rec.concat (header b) 37 s
def seed (b : Bool) := input b roll

theorem boot (b : Bool) (s : Tape) : At (input b s) 37 (Flip.line b 0) := by
  have r : walk (List.replicate 15 cold) (header b) 37=Flip.line b 0 := by
    cases b <;> decide +kernel
  have e : ∀i<37,input b s i=header b i := fun _ l => if_pos l
  exact (launch e 15).trans r

theorem single (b v : Bool) (s : Tape) : replace (input b s) 23 v=input v s := by
  have r (b v : Bool) (i : Fin 37) : i.val≠23 → header b i.val=header v i.val := by
    decide +revert +kernel
  funext i
  rw [replace]
  split
  · subst i;cases v <;> rfl
  rw [input,input,Rec.concat,Rec.concat]
  split
  · exact r b v ⟨i,by assumption⟩ (by assumption)
  rfl

theorem exterior (b : Bool) : Repeats (seed b) 37 1547 := by
  have z : Repeats roll 0 1547 := by intro i _;simp [roll]
  exact joinRepeats z _ 37

def cut (k : Nat) := 37+1547*k
def pulses (b : Bool) (k : Nat) := amount b*k

theorem forever (b : Bool) (k : Nat) :
    At (seed b) (cut k) (Flip.line b (pulses b k)) := by
  simpa only [Nat.zero_add] using repeated (boot b roll) (Rec.tail _ _ _) k

theorem gap (k : Nat) : pulses false k=pulses true k+k := by
  change 9*k=8*k+k
  omega

variable {n i j : Nat} {b : Bool} {x : Tape}

theorem readAt (h : At x (n+1) (Flip.line b i)) (l : j≤i) :
    passes x (15*j+1) n=(i==j) := by
  induction j generalizing x i with
  | zero =>
    change (state x (n+1)).bit=_
    cases i with
    | zero => rw [(List.cons.inj h).1];rfl
    | succ i => rw [(List.cons.inj (Flip.extra h).1).1];rfl
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [show 15*(j+1)+1=15+(15*j+1) by omega,passes_add,ih (Flip.extra h).2 (by omega)]
      simp

def clock (k : Nat) := date (cut k) (120*k+1)
def location (k : Nat) : Int := ↑(clock k)-↑(cut k-1:Nat)

theorem sampled (b : Bool) (k : Nat) (p : 0<k) :
    run (RingScan.row (seed b)) (clock k) (location k)=b := by
  have h := forever b k
  rw [show cut k=cut k-1+1 by unfold cut;omega] at h
  have r : 8*k≤pulses b k := by
    cases b
    · rw [gap];exact Nat.le_add_right _ _
    · exact Nat.le_refl _
  have z := readAt h r
  rw [show 15*(8*k)+1=120*k+1 by omega] at z
  have e : (pulses b k==8*k)=b := by
    cases b
    · exact beq_eq_false_iff_ne.mpr (show 9*k≠8*k by omega)
    · exact beq_self_eq_true _
  rw [e] at z
  have a := observe (seed b) (cut k) (120*k+1) (cut k-1)
    (by unfold cut;omega) (by unfold cut;omega)
  simpa only [clock,location,atTime,Cascade.frame,Int.zero_add] using a.trans z

theorem ordered (k : Nat) : clock k<clock (k+1) := by
  rw [clock,clock,show 120*(k+1)+1=120*k+1+120 by omega]
  have a : 120*k+1+120≤cut (k+1) := by unfold cut;omega
  have b : 2^(cut k)*2≤2^(cut (k+1)) := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold cut;omega)
  have c : cut (k+1)<2^cut (k+1) := Nat.lt_two_pow_self
  have d : 120*k+1+120≤2^(cut k)+120 := by
    have h : cut k<2^cut k := Nat.lt_two_pow_self
    unfold cut at *;omega
  have e : 120<2^(cut k) := Nat.lt_of_lt_of_le (by decide : 120<2^7)
    (Nat.pow_le_pow_right (by decide) (by unfold cut;omega))
  unfold date;omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Shift
