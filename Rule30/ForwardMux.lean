import Rule30.ForwardMuxCascade

/-!
Four autonomous operations repeat in a 32,768-tick cycle. Two
independent pairs of raw bits are addressed. The value written
to the first pair is used by the next write to the second. All
four bits return after a positive data-dependent delay. A second
cut through the cycle is a multiplexer, and every fourth answer
feeds a sequence of unbounded carries. The four-cell state is
finite and there is no general return path from higher rays.
-/
namespace Rule30.ForwardMux
open RingScan
open ForwardWall (Edge rays actual Through)

def phaseAt (p : Phase) : Nat → Phase
  | 0 => p
  | n+1 => (phaseAt p n).next

def time (p : Phase) : Nat → Nat
  | 0 => 0
  | n+1 => time p n+(phaseAt p n).duration

def Visit (p : Phase) (x y z : Tape) :=
  let w := read x
  let q := w.address p
  let v := read z
  phase x=p ∧ 4≤gap p x ∧ gap p x<p.duration ∧ Loaded p y ∧ read y=w ∧ z=compute p y ∧
  v.first.get p.choose=(!w.first.get p.choose) ∧
  v.first.get (!p.choose)=w.first.get (!p.choose) ∧
  v.second.get q=(w.second.get q ^^ w.enable p) ∧
  v.second.get (!q)=w.second.get (!q)

def Running (z : Row) (p : Phase) :=
  ∀ k, let u := phaseAt p k
       let a := time p k
       let x := rays z a
       Visit u x (rays z (a+gap u x)) (rays z (time p (k+1)))

def patch (w : Word) (s : Bool) (v : Tape) (n : Nat) : Tape := fun i =>
  if i≤53 then (w.seed .p0 s).testBit i else
  if i<54+n then v (i-54) else decide (i=54+n)

variable {p : Phase} {x : Tape} {f : Nat}

theorem Anchor.visit (h : Anchor p x) :
    Visit p x (steps x (gap p x)) (steps x p.duration) := by
  have a := (read x).first.bounds p
  have e : read (steps x (gap p x))=read x := h.reload
  unfold Visit
  dsimp only
  rw [h.step.2]
  exact ⟨h.phase,a.1,a.2.2,h.loaded,e,h.compute.symm,(read x).normal p⟩

theorem Anchor.at_time (h : Anchor p x) (k : Nat) :
    Anchor (phaseAt p k) (steps x (time p k)) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [time,steps_add,phaseAt];exact ih.step.1

theorem Anchor.running (h : Anchor p x) : Running (row x) p := by
  intro k
  simp only [actual,time,steps_add]
  exact (h.at_time k).visit

theorem increasing (p : Phase) (k : Nat) : 3716*k≤time p k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have t : 3716≤(phaseAt p k).duration := by cases phaseAt p k <;> decide
    rw [time,Nat.mul_succ]
    omega

theorem initialized (w : Word) (s : Bool) (v : Tape) (n : Nat) :
    let x := patch w s v n
    Edge x (54+n) ∧ Anchor .p0 x ∧ read x=w ∧ x 52=s ∧
    (∀ j<n, x (54+j)=v j) ∧ Running (row x) .p0 := by
  let x := patch w s v n
  have t : Through x (w.seed .p0 s).testBit 53 := fun _ r => if_pos r
  have a := (w.seed_ok .p0 s).2.2
  have h : Anchor .p0 x := fun j e => (t j (by omega)).trans (a.1 _ e)
  refine ⟨⟨?_,?_⟩,h,(same t).trans a.2.1,(t _ (by decide)).trans a.2.2,?_,h.running⟩
  · simp [patch,show 53<54+n by omega]
  · intro j r
    simp [patch,show ¬j≤53 by omega,show ¬j<54+n by omega,show j≠54+n by omega]
  intro j r
  simp [patch,show ¬54+j≤53 by omega,show 54+j<54+n by omega,Nat.add_sub_cancel_left]

private def single (v i : Nat) := if i=0 then v else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem startup :
    Equation 1588 visible (single 6953) (single Phase.p0.stem) := by
  unfold Equation
  decide +kernel

theorem original :
    Anchor .p0 (steps (6953:Nat).testBit 1588) ∧
    read (steps (6953:Nat).testBit 1588)=⟨⟨false,false⟩,⟨false,false⟩⟩ := by
  have h : Through (steps (6953:Nat).testBit 1588) Phase.p0.stem.testBit 53 := by
    intro i l
    have t : visible.testBit i=true := by
      rw [visible,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : i<54)]
    have q := checked startup (by decide) (show 0<32 by decide) (by omega) t
    simp only [single,if_pos rfl] at q
    exact q
  exact ⟨h.short (by decide), (same h).trans (by decide)⟩

theorem experiment (h : Anchor .p0 x) (k : Nat) :
    let t := 2860+32768*k
    let y := rays (row x) t
    Mux y ∧ rays (row x) (t+32768) 53=(y 53 ^^ control y) := by
  dsimp only
  rw [actual,actual,steps_add x (2860+32768*k) 32768,steps_add x 2860 (32768*k)]
  have t := h.mux.calls k
  exact ⟨t,t.execute⟩

end Rule30.ForwardMux
