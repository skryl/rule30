import Rule30.CouplerStripeAbacusSwitch

/-! A physically stored bit at offset seven determines the duration
of the next repair. It is the complemented second binary digit of
the sum. No observation or scheduling is used to write this bit. -/
namespace Rule30.WriteChain.Abacus
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {n a b : Nat}

theorem parity (v : Nat) : digit (octet v).val=digit v :=
  congrArg (fun k : Nat => decide (k=1)) (show (octet v).val%2=v%2 by
    unfold octet;dsimp;omega)

theorem complement (v : Nat) : carry (octet v)=(!digit (v/2)) := by
  rw [Bool.eq_iff_iff]
  simp [carry,digit,octet]
  omega

theorem Loaded.first (h : Loaded x n a b) :
    Duplex.Wait (run x b) (head b) (pause (octet (a+b))) := by
  rw [pause,Abacus.parity]
  exact h.arrival.release

theorem Loaded.latch (h : Loaded x n a b) :
    let r := octet (a+b)
    stage (run (run x b) (pause r)) (head b) 7=carry r := by
  let r := octet (a+b)
  exact (h.window _ _ (by have := intervals r;dsimp [r] at *;omega)).trans
    (Abacus.latch r).1

theorem Loaded.rearmed (h : Loaded x n a b) :
    Armed (run (run x b) (pause (octet (a+b)))) (head b+1) := by
  let r := octet (a+b)
  have u := intervals r
  have g := h.first.2
  have p := (h.initial.later (pause r) (by omega)).west
  constructor
  · intro j l
    by_cases e : j≤2*↑(head b)
    · exact p j e
    rcases show j=2*↑(head b)+1 ∨ j=2*↑(head b)+2 by omega with f|f
    · rw [f,low]
      exact g.1
    rw [f,alternating.two,high]
    exact g.2
  have c := h.window
  unfold stage at c
  have lim := intervals (octet (a+b))
  rw [show 2*↑(head b+1:Nat)+(1:Int)=2*↑(head b)+↑(3:Nat) by omega,
      show 2*↑(head b+1:Nat)+(2:Int)=2*↑(head b)+↑(4:Nat) by omega,
      show 2*↑(head b+1:Nat)+(3:Int)=2*↑(head b)+↑(5:Nat) by omega,
      show 2*↑(head b+1:Nat)+(4:Int)=2*↑(head b)+↑(6:Nat) by omega,
      c _ 3 (by omega),c _ 4 (by omega),c _ 5 (by omega),c _ 6 (by omega)]
  exact (Abacus.latch r).2

theorem Loaded.second (h : Loaded x n a b) :
    let r := octet (a+b)
    let y := run (run x b) (pause r)
    Duplex.Wait y (head b+1) (again (stage y (head b) 7)) := by
  have e := h.rearmed.switch
  rw [pin,show 2*↑(head b+1:Nat)+(5:Int)=2*↑(head b)+↑(7:Nat) by omega] at e
  exact e

end Rule30.WriteChain.Abacus
