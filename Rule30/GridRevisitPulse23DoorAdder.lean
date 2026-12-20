import Rule30.GridRevisitPulse23Door

/-!
A live end bit and the active phase of a separate operand yield sum and
carry on one ray. A second cone gates a generated command by the operand.
Overriding the command changes the output exactly in the enabled phase.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Door

variable {v : List Op} {b : Bool} {j : Nat}

theorem arithmetic (l : Legal v b.toNat) (a : Bank.Data) (u : j≤value v b.toNat) :
    let x := read v b a j
    let e := j==value v b.toNat
    let z := Release.bit (a 0) j
    x 0 17=e ∧ x 0 12=(e && !z) ∧ x 1 12=(e ^^ !z) ∧
    2*(x 0 12).toNat+(x 1 12).toNat=e.toNat+(!z).toNat ∧
    x 1 20=(e || z) ∧ x 1 21=(!(e || z)) := by
  obtain ⟨c,h,f,r,d,g,y⟩ := pre l a u
  have next (p : Nat) : read v b a j 1 (p+2)=
      (read v b a j 0 (p+2) ^^ (read v b a j 0 (p+1) || read v b a j 0 p)) :=
    Logic.step _ _ (port v+p)
  have t : read v b a j 1 12=(read v b a j 0 12 ^^
      (read v b a j 0 10 || read v b a j 0 11)) := by rw [Bool.or_comm];exact next 10
  have m : read v b a j 1 20=(read v b a j 0 20 ^^
      (read v b a j 0 19 || read v b a j 0 18)) := next 18
  have n : read v b a j 1 21=(read v b a j 0 21 ^^
      (read v b a j 0 20 || read v b a j 0 19)) := next 19
  dsimp only
  rw [t,m,n,c,h,f,r,d,g,y]
  generalize (j==value v b.toNat)=e
  generalize Release.bit (a 0) j=z
  revert e z;decide +kernel

def trial (v : List Op) (b : Bool) (a : Bank.Data) (j : Nat) :=
  Rec.trial (row (start b v a)) (instant v j)
    (↑(instant v j)-↑(ray v 18)) (!read v b a j 0 18)

theorem enable (l : Legal v b.toNat) (a : Bank.Data) (u : j≤value v b.toNat) :
    Rule30.run (trial v b a j) 1 (↑(instant v j+1:Nat)-↑(ray v 20))=
      (read v b a j 1 20 ^^ Release.bit (a 0) j) := by
  obtain ⟨_,_,_,c,d,g,_⟩ := pre l a u
  have f := (arithmetic l a u).2.2.2.2.1
  let t := instant v j
  have e (r : Nat) (p : r≠18) :
      trial v b a j (↑t-↑(ray v r))=read v b a j 0 r := by
    rw [trial,Rec.trial,if_neg (by unfold t ray;omega)]
    rfl
  have m : trial v b a j (↑t-↑(ray v 18))=(!read v b a j 0 18) := if_pos rfl
  rw [Rule30.run,Rule30.step,Rule30.run,localRule,
    show (↑(instant v j+1:Nat)-↑(ray v 20)-1:Int)=↑t-↑(ray v 20) by unfold t;omega,
    show (↑(instant v j+1:Nat)-↑(ray v 20)+1:Int)=↑t-↑(ray v 18) by unfold t ray;omega,
    show (↑(instant v j+1:Nat)-↑(ray v 20):Int)=↑t-↑(ray v 19) by unfold t ray;omega,
    e 20 (by decide),e 19 (by decide),m,c,d,g,f]
  generalize (j==value v b.toNat)=e
  generalize Release.bit (a 0) j=z
  revert e z;decide +kernel

end Door

end Rule30.Grid.Revisit.Pulse23
