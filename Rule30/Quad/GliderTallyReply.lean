import Rule30.Quad.GliderTallyReset
import Rule30.Quad.GliderTallyReplies
import Rule30.Quad.GliderTallyRedirect

/-!
The final late observation reads two literal operands. Its answer
survives all sixteen choices of original pair and substituted pair.
In one case changing only the lower written operand redirects the
following addition while preserving the rest of the program.
-/
namespace Rule30.Quad.Glider.Tally
open Ruler Packet
open Table (Reach Stable)

variable {x : Row} {j k : Int} {s : Stream} {a b u v : Bool} {n : Nat}

def reply (a b u v : Bool) := resultAt (.probe a b) (lastLength a b) u v

set_option maxRecDepth 16000 in
private theorem response (h : Input x k a b)
    (r : Reach (resetAt (.probe a b) (lastLength a b) u v) (reply a b u v)) :
    Has (frame (put (frame x 1035) k u v) 67) k 1113 (reply a b u v).raw :=
  (r (reload h.before u v)).2

theorem Input.responses (h : Input x k a b) (u v : Bool) :
    Has (frame (put (frame x 1035) k u v) 67) k 1113 (reply a b u v).raw := by
  cases a <;> cases b <;> cases u <;> cases v
  · exact response h reply00Pass
  · exact response h reply01Pass
  · exact response h reply02Pass
  · exact response h reply03Pass
  · exact response h reply10Pass
  · exact response h reply11Pass
  · exact response h reply12Pass
  · exact response h reply13Pass
  · exact response h reply20Pass
  · exact reply21 h
  · exact response h reply22Pass
  · exact response h reply23Pass
  · exact response h reply30Pass
  · exact response h reply31Pass
  · exact response h reply32Pass
  exact response h reply33Pass

set_option maxRecDepth 16000 in
theorem Input.read (h : Input x k a b) (u v : Bool) :
    frame (put (frame x 1035) k u v) 67 (k+1112)=(!u && v) := by
  refine (h.responses u v 1112 (by decide)).symm.trans ?_
  cases a <;> cases b <;> cases u <;> cases v <;> decide +kernel

theorem Input.held (h : Input x k a b) :
    frame x 1035 (k+1145)=a ∧ frame x 1035 (k+1144)=(!b) := by
  have g : Ink (frame x 1035) k a b false := h.idle ⟨22,by decide⟩
  exact ⟨by simpa using g.upper,by simpa using g.lower⟩

theorem Input.answer (h : Input x k a b) :
    frame x 1102 (k+1112)=Tally.answer a b := by
  have z := h.read a (!b)
  rw [putOriginal h.held.1 h.held.2,←add] at z
  exact z.trans (by cases a <;> cases b <;> decide)

/-- At the last strictly positive comparison the written lower
value is !b. The decision 67 ticks later is the NOR of a,b. -/
theorem Pending.last (h : Pending x j (n+1) s) (p : s 0=.probe a b) :
    let y := frame x (46*n+1081)
    y (j-1379)=a ∧ y (j-1380)=(!b) ∧ frame y 67 (j-1412)=answer a b ∧
    ∀ u v,frame (put y (j-2524) u v) 67 (j-1412)=(!u && v) := by
  have f := h.arrive p
  dsimp only
  rw [show 46*n+1081=46*(n+1)+1035 by omega,add x,
    show j-1379=j-2524+1145 by omega,show j-1380=j-2524+1144 by omega,
    show j-1412=j-2524+1112 by omega]
  exact ⟨f.held.1,f.held.2,by rw [←add];exact f.answer,f.read⟩

def request (x : Row) (j : Int) := Courier.set (frame x 1035) (j-1380) true

set_option maxRecDepth 16000 in
private theorem lateChange (h : Machine x j false s) (p : s 0=.probe false true) :
    let z := request x j
    frame x 1035 (j-1380)=false ∧ frame z 67 (j-1412)=true ∧
    Machine (frame z 920) (j-2524) true (rest s 1) := by
  have a : Input x (j-2524) false true := Input.ofPair (by rw [←p];exact h.bank.first)
    (by rw [Int.sub_add_cancel];exact h.mark)
  have w : put (frame x 1035) (j-2524) false true=request x j := by
    have g : Courier.set (frame x 1035) (j-2524+1145) false=frame x 1035 := by
      funext i
      rw [Courier.set]
      split
      next e => rw [e,a.held.1]
      rfl
    rw [put,g,show j-2524+1144=j-1380 by omega]
    rfl
  have z := a.read false true
  rw [w,show j-2524+1112=j-1412 by omega] at z
  refine ⟨by rw [show j-1380=j-2524+1144 by omega];exact a.held.2,z,?_⟩
  have t := reload a.before false true
  rw [w] at t
  obtain ⟨b,c⟩ := relayPass t
  have d : Stable (request x j) (j-2524) 44 920 := by
    intro i hi
    change Has _ _ _ (clock i)
    rw [clock_eq (s:=1035+i) (by omega),clock,show 44+(1035+i)=1079+i by omega]
    exact b i hi
  have l := h.step.quiet
  rw [p] at l
  have r := h.bank.tail.wait (phase_zero false) (t:=1035) (fun i hi => l i (Nat.lt_trans hi (by decide)))
  have f : Courier.Below (request x j) (frame x 1035) (j-2524) := by
    intro i hi
    rw [request,Courier.set,if_neg (by omega)]
  exact ⟨c,((r.keep f).wait (by decide) d).align (by decide)⟩

theorem Machine.relay (h : Machine x j false s)
    (p : s 0=.probe false true) (g : s 1=.gain) :
    let z := request x j
    frame x 1035 (j-1380)=false ∧ frame x 1102 (j-1412)=false ∧ frame z 67 (j-1412)=true ∧
    frame x 1932 (j-2581)=false ∧ frame z 920 (j-2581)=true ∧
    Machine (frame x 3864) (j-5048) false (rest s 2) ∧
    Machine (frame z 2875) (j-5048) false (rest s 2) := by
  have f : Input x (j-2524) false true := Input.ofPair (by rw [←p];exact h.bank.first)
    (by rw [Int.sub_add_cancel];exact h.mark)
  obtain ⟨a,b,c⟩ := lateChange h p
  have d := h.step.ready
  rw [p] at d
  change Machine (frame x 1932) (j-2524) false (rest s 1) at d
  have u := d.step.ready
  have v := c.step.ready
  rw [show rest s 1 0=.gain from g,rest_add,show j-2524-2524=j-5048 by omega,←add] at u v
  refine ⟨a,by rw [show j-1412=j-2524+1112 by omega];exact f.answer,b,?_,?_,u,v⟩
  · rw [show j-2581=j-2524-2524+2467 by omega]
    exact d.bank.first.active.2
  rw [show j-2581=j-2524-2524+2467 by omega]
  exact c.bank.first.active.2

end Rule30.Quad.Glider.Tally
