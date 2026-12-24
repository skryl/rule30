import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDivideTableBlock

/-!
One dividend determines both a quantity to add and the next rear state.
The returned state can select a further command. The two fronts and
all local sign contacts below are ordinary forward Rule 30 samples.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Divide

namespace Table

variable {n B i j d z k a h : Nat} {f : Tape → Tape}

def source (f : Tape → Tape) (n d k : Nat) (g y : Nat → Nat) :=
  pack (edge n d k) (Divide.build f n d k) (program g y d)
def last (n d k : Nat) (g y : Nat → Nat) := edge n d k+width (program g y d)
def bias (B d k : Nat) (g y : Nat → Nat) := count B d k+cost (program g y d)+2

theorem mapped (p : Supports f n B i (encode d k a)) (v : a≤k) (g y : Nat → Nat) :
    let z := a%(d+1)
    Supports (source f n d k g y) (last n d k g y) (bias B d k g y)
      (i+a/(d+1)+g z) (y z) := by
  have u : a%(d+1)≤d := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  exact selected g y u (fun s => Divide.result p v s)

/-- The selector can be followed by another bank without introducing
any interpretation of the data into the patch constructor. -/
theorem follow (p : Supports f n B i (d-z)) (u : z≤d) (g y : Nat → Nat)
    (t : y z≤h) (g' y' : Nat → Nat) :
    let w := program g (fun r => h-y r) d
    let w' := program g' y' h
    Supports (pack n f (w++w')) (n+width (w++w')) (B+cost (w++w')+4)
      (i+g z+g' (y z)) (y' (y z)) := by
  have e := selected g' y' t (selected g (fun r => h-y r) u p)
  let w := program g (fun r => h-y r) d
  let w' := program g' y' h
  obtain ⟨c,l,m⟩ := join n f w w'
  dsimp only
  rw [c,l,m,←Nat.add_assoc n,show B+(cost w+cost w')+4=B+cost w+2+cost w'+2 by omega]
  exact e

def output (f : Tape → Tape) (n : Nat) := Double.config (f (layout material)) n

def time (B r : Nat) := 28+15*(B+r)
def pulseAt (x : Row) (B r : Nat) := Rule30.run x (time B r) (↑(time B r)+408)
def debit (x : Row) (B r : Nat) := rayBit x (808+15*B+15*r)
def flag (x : Row) (B r : Nat) :=
  let u := 808+15*B+15*r+5
  Rule30.run x u (↑u-711)

theorem direct (p : Supports f n B i j) :
    let x := output f n
    Rule30.run x 1 278=(j==0) ∧
    (∀r≤i,pulseAt x B r=(r != i)) ∧
    (∀r≤credit i j,debit x B r=(r != credit i j)) ∧
    flag x B (credit i j)=(j != 0) := by
  have h := p (layout material)
  have e := (Double.contact (Double.runs h.ends.back h.fixed) h.supply).2.2
  have t := h.toInput.creditRead
  have v := h.size
  refine ⟨?_,?_,?_,?_⟩
  · rw [←run_eq] at e
    rw [output,Double.translate]
    dsimp only [atTime,Cascade.frame] at e
    rw [show (278:Int)-↑(n+407 : Nat)=0+1-↑(n+130 : Nat) by omega]
    exact e
  · intro r l
    have q := forward_sample (n:=n-1) (r:=B+r) (a:=B+i)
      (x:=steps (f (layout material)) 28)
      (by rw [show n-1+1=n by omega];exact h.ends.front) (by omega)
    rw [run_eq,←steps_add,←run_eq] at q
    dsimp only [atTime,Cascade.frame] at q
    rw [pulseAt,time,output,Double.translate,show (↑(28+15*(B+r) : Nat):Int)+408-
      ↑(n+407 : Nat)=0+↑(28+15*(B+r) : Nat)-↑(n-1 : Nat) by omega,q]
    by_cases w : r=i
    · simp [w]
    rw [bne_iff_ne.mpr w]
    exact bne_iff_ne.mpr (by omega)
  · intro r l
    rw [debit,output,Bundle.sampleAt]
    exact t.1 r l
  have q := t.2
  change steps _ (808+15*B+15*credit i j+5) (n+1120-2)=(j != 0) at q
  rw [←run_eq] at q
  dsimp only [atTime,Cascade.frame] at q
  rw [flag,output,Double.translate]
  rw [←q]
  congr 1 <;> omega

end Table

end Divide

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
