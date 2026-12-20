import Rule30.Selector

namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

private theorem chunk {l w : Nat} {u v : Trace} (hn : 2≤n)
    (h : Mark x n u) (p : Window x n (l+2) w.testBit)
    (m : 4≤u.length) (e : examine l w [] u v=true) : Mark x (n+(l+2)) v := by
  rw [past_irrelevant m _ _ _ (trace x n 4)] at e
  exact ⟨examine_ok hn p rfl h.future e⟩

private theorem part {w l : Nat} (p : Window x n 34 (Write.code d).testBit)
    (m : j+l≤34) (v : ∀r : Fin l,(Write.code d).testBit (j+r.val)=w.testBit r.val) :
    Window x (n+j) l w.testBit := by
  intro r hr
  rw [Nat.add_assoc,p _ (by omega)]
  exact v ⟨r,hr⟩

theorem slow_head (hn : 2≤n) (h : Mark x n (trigger c)) (p : Window x n 34 (Write.code d).testBit) :
    Distance x (n+34) 2 ∧ Mark (steps x 24) (n+34) (finish d c) := by
  have u := chunk (l:=8) (v:=start c) (w:=0x3a8) hn h
    (part (j:=0) p (by decide) (by cases d <;> decide +kernel))
    (by cases c <;> decide) (by cases c <;> decide +kernel)
  have v := chunk (l:=10) (v:=inside d c) (w:=Write.middle d) (by omega) u
    (part (j:=10) p (by decide) (by cases d <;> decide +kernel))
    (by cases c <;> decide) (by cases c <;> cases d <;> decide +kernel)
  rw [Nat.add_assoc] at v
  have y := chunk (l:=10) (v:=(stack 2).reverse++finish d c) (w:=Write.last d) (by omega) v
    (part (j:=22) p (by decide) (by cases d <;> decide +kernel))
    (by cases c <;> cases d <;> decide) (by cases c <;> cases d <;> decide +kernel)
  rw [Nat.add_assoc] at y
  obtain ⟨a,b⟩ := Live.split y.future
  exact ⟨a,⟨b⟩⟩


end Rule30.Selector
