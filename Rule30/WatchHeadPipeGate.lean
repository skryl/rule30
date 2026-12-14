import Rule30.WatchHeadPipeRows

/-!
At one phase a single three-sweep gate accepts *any* pair Y,U
independently of Z,V. At the preceding phase the first sweep writes
both operands from two independent cells. The gate updates R and
selects the timing of the next write on T.
-/
namespace Rule30.HeadPipe
open Ruler (frame add)

variable {x : Row} {y z : Bool}

def put (x : Row) (j : Int) (b : Bool) : Row := fun k => if k=j then b else x k

theorem Ready.put (h : Ready x) (j : Int) (p : j<5) (b : Bool) :
    Ready (HeadPipe.put x j b) := by
  intro k hk
  rw [HeadPipe.put,if_neg (by omega),h _ hk]

/-- Diagnostic. Both records can be set to arbitrary replacement
bits at the handover. The next second-pair write depends only on
the value in the one just written. -/
theorem Ready.replace (h : Ready x) (b c : Bool) :
    let f := frame x 512
    let j := firstSite (x 4)
    let k := firstSite (!x 4)
    let g := HeadPipe.put (HeadPipe.put f j b) k c
    let w := frame g 512
    w (secondSite b)=(!f (secondSite b)) ∧ w (secondSite (!b))=f (secondSite (!b)) := by
  have p (a : Bool) : firstSite a<5 := by cases a <;> decide
  have q := ((h.step.1.put _ (p (x 4)) b).put _ (p (!x 4)) c).move
  have f := h.move.1
  dsimp only at q f ⊢
  have v := q.2.2.2
  cases a : x 4 <;> cases b <;>
    simpa [HeadPipe.put,secondSite,firstSite,f,a] using v

/-- A gate on two unrestricted operands, even when the other data
and all lower memory are arbitrary. -/
theorem Ready.gate (h : Ready x) (p : x 4=true) :
    frame x 1536 (-1)=(x (-1) ^^ ((!x 3) || x 1)) := by
  have q := congrArg State.r (h.forever 3).2
  rw [third (observe x) p,show 512*3=1536 by decide] at q
  simpa only [observe] using q

theorem Ready.returned (h : Ready x) :
    (∀ j≥0, frame x 2048 j=x j) ∧
    frame x 2048 (-1)=(x (-1) ^^ (x 4 ^^ x 1 ^^ (x 3 || x 2))) := by
  have q := h.forever 4
  have e := fourth (observe x)
  dsimp only at e
  rw [←q.2,show 512*4=2048 by decide] at e
  dsimp only [observe] at e
  obtain ⟨a,b,c,d,f,g⟩ := e
  refine ⟨?_,g⟩
  intro j hj
  by_cases p : 5≤j
  · exact (q.1 j p).trans (h j p).symm
  have k : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases k with rfl|rfl|rfl|rfl|rfl
  · exact f
  · exact d
  · exact c
  · exact b
  exact a

structure Machine (y z : Bool) (x : Row) : Prop where
  ready : Ready x
  state : observe x=start y z (x (-1)) (x (-2))

/-- First sweep, with Y, Z, R, T and the entire lower payload free.
Y and U are the operands of the forthcoming gate. -/
theorem Machine.supply (h : Machine y z x) :
    let f := frame x 512
    f 4=true ∧ f 3=(!y) ∧ f 2=z ∧ f 1=z ∧ f 0=z ∧ f (-1)=x (-1) := by
  have k := h.ready.step.2
  rw [h.state] at k
  have e := first y z (x (-1)) (x (-2))
  dsimp only at e
  rw [←k] at e
  have d := congrArg State.a k
  dsimp only [observe] at e
  dsimp only [observe,advance,start] at d
  exact ⟨d,e⟩

/-- OR from two freshly written operands. A second-pair update
uses the new Y to choose between the two physical records. -/
theorem Machine.run (h : Machine y z x) :
    let f := frame x 512
    let g := frame f 512
    let r := frame x 2048 (-1)
    g 1=(f 1 ^^ f 3) ∧ g 0=(f 0 ^^ !f 3) ∧
    r=(f (-1) ^^ ((!f 3) || f 1)) ∧ r=(x (-1) ^^ (y || z)) := by
  have a := h.supply.1
  have b := h.ready.step.1.step.2
  simp only [advance,observe,State.mk.injEq,a,↓reduceIte] at b
  have e : frame x 2048 (-1)=
      (frame x 512 (-1) ^^ ((!frame x 512 3) || frame x 512 1)) := by
    rw [show 2048=512+1536 by decide,add]
    exact h.ready.step.1.gate a
  dsimp only
  exact ⟨b.2.2.2.1,b.2.2.2.2.1,e,by rw [e,h.supply.2.2.2.2.2,h.supply.2.1,
    h.supply.2.2.2.1,Bool.not_not]⟩

/-- A separate diagnostic confirming both physical gate inputs.
No change to any other cell is required to supply either input. -/
theorem Machine.operands (h : Machine y z x) (b c : Bool) :
    let f := frame x 512
    let g := put (put f 3 b) 1 c
    frame g 1536 (-1)=(x (-1) ^^ ((!b) || c)) := by
  have e := ((h.ready.step.1.put 3 (by decide) b).put 1 (by decide) c).gate
    (by simp [put,h.supply.1])
  simpa [put,h.supply.2.2.2.2.2] using e

/-- The whole upper controller is back. The next pair of state
bits is updated by a fixed two-bit permutation. -/
theorem Machine.step (h : Machine y z x) :
    let w := frame x 2048
    Machine y z w ∧ w (-1)=(x (-1) ^^ (y || z)) ∧ w (-2)=(x (-2) ^^ !w (-1)) := by
  have q := h.ready.forever 4
  have a := q.2
  rw [h.state,clock] at a
  have b := congrArg State.r a
  have c := congrArg State.t a
  dsimp only [observe,start] at b c
  dsimp only
  refine ⟨⟨q.1,?_⟩,b,?_⟩
  · rw [b,c]
    exact a
  rw [b]
  exact c

theorem Machine.forever (h : Machine y z x) (m : Nat) :
    Machine y z (frame x (2048*m)) := by
  induction m with
  | zero => rwa [Nat.mul_zero,Ruler.origin]
  | succ m ih => rw [Nat.mul_succ,add];exact ih.step.1

/-- Diagnostic replacement of the computed branch register. The
following update of T responds to either replacement value. -/
theorem Machine.dependency (h : Machine y z x) (b : Bool) :
    let w := frame x 2048
    let f := frame (put w (-1) b) 2048
    f (-1)=(b ^^ (y || z)) ∧ f (-2)=(w (-2) ^^ !(b ^^ (y || z))) := by
  let w := frame x 2048
  have r : Machine y z w := h.step.1
  have u : Machine y z (put w (-1) b) := by
    refine ⟨r.ready.put _ (by decide) _,?_⟩
    have f := r.state
    simp only [observe,start,State.mk.injEq] at f
    simp [observe,start,put,f]
  have k := u.step.2
  have e := k.2
  rw [k.1] at e
  simpa [put,w] using And.intro k.1 e

end Rule30.HeadPipe
