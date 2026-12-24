import Rule30.CouplerStripeAbacusDecode

/-! One closed patch computes the sum, branches twice by
physical repair and retains a decodable arbitrary-width register.
These are autonomous operations on the row. Reading the result is
a mathematical decoder, with no claim of a new loaded frame. -/
namespace Rule30.WriteChain.Abacus
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def gap (n b : Nat) := edge n b-(2+b%2)
def branch (x : Row) (b t : Nat) := run (run x b) t

structure Run (x : Row) (n a b : Nat) : Prop where
  init : input x n (origin b)=a%modulus n
  report : First x b
  reception : Duplex.Ready (run x b) (head b) (true,digit (a+b))
  first : Duplex.Wait (run x b) (head b) (pause (octet (a+b)))
  armed : Armed (branch x b (pause (octet (a+b)))) (head b+1)
  saved : stage (branch x b (pause (octet (a+b)))) (head b) 7=(!digit ((a+b)/2))
  second : let y := branch x b (pause (octet (a+b)))
           Duplex.Wait y (head b+1) (again (stage y (head b) 7))
  eighth : Return (run x b) (head b) (finish (octet (a+b)))
  label : tag (run x (b+finish (octet (a+b)))) (head b)=octet (a+b)
  value : output (run x (b+finish (octet (a+b)))) n (head b)=(a+b)%modulus n

variable {x : Row} {n a b : Nat}

theorem Loaded.runSpec (h : Loaded x n a b) : Run x n a b :=
  ⟨h.input,h.triggered,h.arrival,h.first,h.rearmed,
    h.latch.trans (complement _),h.second,h.reset8,h.tagged,h.sum⟩

theorem closed (n a b : Nat) :
    let x := row n a b
    Run x n a b ∧ Rim x (edge n b) ∧ b≤gap n b ∧ Span (run x b) (gap n b) ∧
      (Span (run x (b+4)) (gap n b+4) ↔ digit (a+b)=true) := by
  obtain ⟨h,g⟩ := enclosed n a b
  have l : edge n b+b=2*head b+2+gap n b ∧ b≤gap n b := by
    unfold gap edge head origin
    omega
  have p := h.arrival.spacing (by simp [Duplex.Active]) (g.future b) l.1
  rw [←run_add] at p
  exact ⟨h.runSpec,g,l.2,p.1,p.2.1⟩

/-- Add two to the register while keeping the distance, trigger
and first repair time fixed. The switch pin is inverted, changing
the next physical repair delay. -/
theorem contrast (n a b : Nat) :
    let r := octet (a+b)
    let y := branch (row n a b) b (pause r)
    let z := branch (row n (a+2) b) b (pause r)
    let i := head b+1
    pause (octet (a+2+b))=pause r ∧ Armed y i ∧ Armed z i ∧
      pin z i=(!pin y i) ∧ Duplex.Wait y i (again (pin y i)) ∧
      Duplex.Wait z i (again (!pin y i)) ∧ again (pin y i)≠again (!pin y i) := by
  have p := (enclosed n a b).1.runSpec
  have q := (enclosed n (a+2) b).1.runSpec
  have e : pause (octet (a+2+b))=pause (octet (a+b)) := by
    rw [pause,pause,parity,parity,show digit (a+2+b)=digit (a+b) from
      congrArg (fun t : Nat => decide (t=1)) (show (a+2+b)%2=(a+b)%2 by omega)]
  have f := q.armed
  have g := q.saved
  rw [e] at f g
  let y := branch (row n a b) b (pause (octet (a+b)))
  let z := branch (row n (a+2) b) b (pause (octet (a+b)))
  have c : pin z (head b+1)=(!pin y (head b+1)) := by
    have w (u : Row) : pin u (head b+1)=stage u (head b) 7 := by
      rw [pin,stage,show 2*↑(head b+1:Nat)+(5:Int)=2*↑(head b)+↑(7:Nat) by omega]
    rw [w,w,p.saved,g,Bool.eq_iff_iff]
    simp [digit]
    omega
  refine ⟨e,p.armed,f,c,p.armed.switch,?_,?_⟩
  · rw [←c]
    exact f.switch
  exact (show ∀s,again s≠again (!s) by decide) _

end Rule30.WriteChain.Abacus
