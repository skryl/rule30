import Rule30.BobbinLogicTailTrioMeter

/-! The meter steers a subsequent arithmetic instruction. The stored operand
and the instruction table are identical in both branches. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering.Meter
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {k : Nat} {T : Control.Table 1 k} {r w : Word} {n y t m j steps : Nat} {b : Bool}

theorem continueWith (d : Word) (l : m+(12+t) = address b j)
    (a : Control.Runs T steps [b] n r y w) :
    let u := (Control.supply T steps).load (d.map code)
    let z := seed t (fun c => Echo.resume [c] u) (fun _ => 3) n m
    read z (stamp z (36+3*t+10+55+100*Control.period 1 k*steps)) =
       Control.state r (d.map code) y := by
  have g := reenter t n m ((Control.supply T steps).load (d.map code)) l
  dsimp only at g ⊢
  rw [Fifo.exact] at g
  rw [Fifo.exact,turns.add,g]
  have z := (Control.sufficient T steps).execute a (preserve w d)
  rw [show Control.empty.load (d.map code)=d.map code from List.append_nil _] at z
  exact z

def answer (b : Bool) (z : Nat) := if b then 3*z+3 else 2*z+1
def input (t z m : Nat) := seed t
  (fun c => Echo.resume [c] ((Control.supply Echo.sample 1).load [])) (fun _ => 3) (5*z+1) m

theorem operate (t z m : Nat) {b : Bool} {j : Nat} (l : m+(12+t) = address b j) :
    read (input t z m) (stamp (input t z m) (601+3*t)) =
      Control.state [true] [] (answer b z) := by
  have a : Control.Runs Echo.sample 1 [b] (5*z+1) [true] (answer b z)
      (Control.phases [b] 0 true ++ []) := by
    rw [show answer b z=Factor.eval (Echo.sample [b] true).op z by cases b <;> rfl]
    exact .more (b:=true) (x:=z) rfl
      (by rw [show (Echo.sample [b] true).next=[true] by cases b <;> rfl]; exact .done rfl)
  have g := continueWith [] l a
  rw [show 601+3*t=36+3*t+10+55+100*Control.period 1 0*1 by
    change _=36+3*t+10+55+100*5*1
    omega]
  exact g

/-- One extra initial mark changes which operation is applied at the same sweep. -/
theorem sameClock (z i : Nat) :
    let a := input 0 z (5*i+3)
    let c := input 0 z (5*i+4)
    read a (stamp a 601) = Control.state [true] [] (3*z+3) ∧
    read c (stamp c 601) = Control.state [true] [] (2*z+1) := by
  exact ⟨operate 0 z (5*i+3) (j:=i+3) (b:=true) (by simp [address]; omega),
         operate 0 z (5*i+4) (j:=i+3) (b:=false) (by simp [address]; omega)⟩

/-- At zero initial marks the time spent writing supplies the whole decision. -/
theorem blank (z i : Nat) :
    let a := input (5*i+3) z 0
    let c := input (5*i+4) z 0
    read a (stamp a (601+3*(5*i+3))) = Control.state [true] [] (3*z+3) ∧
    read c (stamp c (601+3*(5*i+4))) = Control.state [true] [] (2*z+1) := by
  exact ⟨operate (5*i+3) z 0 (j:=i+3) (b:=true) (by simp [address]; omega),
         operate (5*i+4) z 0 (j:=i+3) (b:=false) (by simp [address]; omega)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback.Steering.Meter
