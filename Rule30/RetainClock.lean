import Rule30.RetainRegister

/-!
The first eighty ticks read a pair by address, complement the addressed
cell and flip the address. The same operation follows the next return
of the nineteen-bit clock.
-/
namespace Rule30.Rotor.Retain
open Ruler

structure Power (x : Row) (j : Int) : Prop where
  key : x (j+1)=true
  bank : Powered x (j+1) 18525

def startTime (i : Nat) := offset i+1755
def sample (i : Nat) := frame start (startTime i)

variable {x y : Row} {j : Int} {i t : Nat}

theorem Power.copy (h : Power x j) (eq : Above y x j) : Power y j :=
  ⟨(eq _ (by omega)).trans h.key,fun k lo hi => (eq _ (by omega)).trans (h.bank k lo hi)⟩

theorem sample_power (h : threshold 5≤i) : Power (sample i) (atSite i) := by
  let j := atSite i
  have q := (repeated (enough h) 0).1
  have mode : observe (burst i 0) (j+3)=⟨true,true,true,burst i 0 j,burst i 0 (j-1)⟩ := by
    rw [observe,show j+3-1=j+2 by omega,show j+3-2=j+1 by omega,show j+3-3=j by omega,
      show j+3-4=j-1 by omega]
    exact congrArg (fun z => Bank.mk z.1 z.2.1 z.2.2 (burst i 0 j) (burst i 0 (j-1)))
      (show (burst i 0 (j+3),burst i 0 (j+2),burst i 0 (j+1))=(true,true,true) by
        rw [q.header.1,q.header.2.1,q.header.2.2])
  have v := (q.power.shrink (show 1755≤4485+3705*5 by decide)).middle mode
  have eq : sample i=frame (burst i 0) 1755 := by
    rw [sample,startTime,add,burst,visit,Nat.mul_zero,Nat.zero_add]
  rw [eq]
  refine ⟨?_,q.middle.1.shrink (by decide)⟩
  rw [show atSite i+1=j+3-2 by unfold j;omega]
  have z := congrArg Bank.low v
  simp only [observe] at z
  exact z

theorem sample_edge (i : Nat) :
    Rightmost (frame (sample i) (2^i)) (sample i) (atSite i) := by
  rw [sample,← add,Nat.add_comm]
  exact shift i _

def phaseTime (b : Bool) := if b then 3705 else 0
def Triple.turn (s : Triple) (b : Bool) := if b then s.phase else s

private theorem pos (x : Row) (j : Int) :
    observe x (j+1) = ⟨x (j+1), x j,x (j-1),x (j-2),x (j-3)⟩ := by
  rw [observe,show j+1-1=j by omega,show j+1-2=j-1 by omega,show j+1-3=j-2 by omega,
    show j+1-4=j-3 by omega]

theorem Power.phase (h : Power x j) (b : Bool) :
    reg (frame x (phaseTime b)) j=(reg x j).turn b ∧
    frame x (phaseTime b) (j+1)=true ∧
    Powered (frame x (phaseTime b)) (j+1) 14820 := by
  cases b with
  | false => simp only [phaseTime,Bool.false_eq_true,if_false,origin,Triple.turn]
             exact ⟨trivial,h.key,h.bank.shrink (by decide)⟩
  | true =>
    have e := (h.bank.shrink (show 3705≤18525 by decide)).cycle
    rw [pos,pos,h.key] at e
    have a := congrArg Bank.mode e
    have u := congrArg Bank.address e
    have v := congrArg Bank.low e
    have w := congrArg Bank.high e
    simp only [Bank.cycle] at a u v w
    simp only [phaseTime,if_true,reg,Triple.turn,Triple.phase,u,v,w]
    exact ⟨by simp,a,Powered.again h.bank⟩

def Intake (x : Row) (j : Int) :=
  reg (frame x 80) j = (reg x j).read ∧
  frame x 80 (j-3) = (x (j-3) ^^ (reg x j).selected)

theorem Power.intake (h : Power x j) (b : Bool) :
    Intake (frame x (phaseTime b)) j := by
  obtain ⟨_,v,q⟩ := h.phase b
  have e := (q.shrink (show 80≤14820 by decide)).instruction
  rw [pos,pos,v] at e
  have s := congrArg Bank.address e
  have u := congrArg Bank.low e
  have w := congrArg Bank.high e
  have z := congrArg Bank.target e
  simp only [Bank.instruction,Bank.selected] at s u w z
  simp [Intake,reg,Triple.read,Triple.selected,s,u,w,z]

theorem Power.arrive (h : Power x j) (b : Bool) :
    signal (frame x (phaseTime b)) (j+1) :=
  fun k hk => (h.phase b).2.2 _ (by omega) (by omega) |>.trans (by
    rw [show j+1+1+k-(j+1+1)=↑k by omega])

end Rule30.Rotor.Retain
