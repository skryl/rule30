import Rule30.DoubleRelayReelThree

/-!
Entire valid code substitutions work at every visit. At the recurrent
111 phase either of the adjacent raw bits A,B can instead be toggled by
itself, with a permanent effect on the middle Rule 110 output. The two
experiments here leave every other site unchanged.
-/
namespace Rule30.DoubleRelay.Reel.Three
open Packet Routing Routing.Op
set_option Elab.async false

def replace (x : Row) (s : State) : Row := fun i =>
  if 0≤i ∧ i<11 then (code s).testBit i.toNat else x i
def pin (b : Bool) : Int := if b then 9 else 8
def alter (x : Row) (b : Bool) := Recurrent.toggle x (pin b)
def cycle (b : Bool) : State := (true,b,true)
def other (b : Bool) : State := if b then cycle false else (false,true,true)

variable {x : Row} {s : State} {b : Bool}

theorem outside (x : Row) (s : State) (i : Int) (l : i<0 ∨ 11≤i) :
    replace x s i=x i := if_neg (by omega)

theorem Live.substitute (h : Live x s) (k : Nat) (z : State) :
    Live (replace (frame x k) z) z := by
  refine ⟨fun i l => (outside _ _ i (Or.inl l)).trans ((h.again k).left i l),?_⟩
  intro i hi
  rw [replace,if_pos (by omega)]
  simp

theorem Live.restart (h : Live x s) (k : Nat) (z : State) (j : Nat) :
    read (frame (replace (frame x k) z) j)=states z j :=
  ((h.substitute k z).again j).here.read

theorem only (x : Row) (b : Bool) (i : Int) :
    alter x b i≠x i ↔ i=pin b := Recurrent.toggle_one _ _ _

private theorem changed (h : Live x s) (b : Bool) :
    LeftEq (alter x b) west ∧
      Has (alter x b) 0 11 (code s ^^^ (1 <<< (pin b).toNat)) := by
  refine ⟨?_,?_⟩
  · intro i l
    have p : 0≤pin b := by cases b <;> decide
    rw [alter,Recurrent.toggle,if_neg (by omega)]
    exact h.left _ l
  · cases b
    · exact Recurrent.changed h.here 8
    · exact Recurrent.changed h.here 9

theorem flipMiddle (h : Live x (cycle b)) :
    Live (alter x true) (cycle (!b)) := by
  obtain ⟨v,z⟩ := changed h true
  have e (b : Bool) : code (cycle b) ^^^ (1 <<< (pin true).toNat)=code (cycle (!b)) :=
    by decide +revert +kernel
  rw [e] at z
  exact ⟨v,z⟩

theorem flipEither (h : Live x (cycle true)) (b : Bool) :
    Live (alter x b) (other b) := by
  obtain ⟨v,z⟩ := changed h b
  have e (b : Bool) : code (cycle true) ^^^ (1 <<< (pin b).toNat)=code (other b) :=
    by decide +revert +kernel
  rw [e] at z
  exact ⟨v,z⟩

theorem next (b : Bool) : update (cycle b)=cycle (!b) := by decide +revert +kernel

theorem persists (p : Live x (cycle b)) (k : Nat) :
    ∃ d, Live (frame x k) (cycle d) ∧ Live (frame (alter x true) k) (cycle (!d)) := by
  have e : ∃ d, states (cycle b) k=cycle d ∧ states (cycle (!b)) k=cycle (!d) := by
    induction k with
    | zero => exact ⟨b,rfl,rfl⟩
    | succ k ih =>
      obtain ⟨d,a,c⟩ := ih
      refine ⟨!d,?_⟩
      rw [states,states,a,c,next,next]
      exact ⟨rfl,rfl⟩
  obtain ⟨d,a,c⟩ := e
  refine ⟨d,?_⟩
  rw [← a,← c]
  exact ⟨p.again k,(flipMiddle p).again k⟩

private theorem opposite (b : Bool) (j : Nat) :
    ∃ d, states (cycle true) (j+1)=cycle d ∧ states (other b) (j+1)=cycle (!d) := by
  induction j with
  | zero =>
    refine ⟨false,rfl,?_⟩
    cases b <;> rfl
  | succ j ih =>
    obtain ⟨d,a,c⟩ := ih
    refine ⟨!d,?_⟩
    change update (states (cycle true) (j+1))=cycle (!d) ∧ update (states (other b) (j+1))=cycle (!!d)
    rw [a,c,next,next]
    exact ⟨rfl,rfl⟩

/-- The result of one changed raw input, at any reached 111. Both choices
of input reverse the middle bit for every strictly later visit. -/
theorem Live.reversal (h : Live x s) (k : Nat) (e : read (frame x k)=cycle true)
    (b : Bool) (j : Nat) :
    let y := alter (frame x k) b
    ∃ d, read (frame x (k+(j+1)))=cycle d ∧ read (frame y (j+1))=cycle (!d) := by
  have z := h.again k
  rw [z.here.read] at e
  rw [e] at z
  obtain ⟨d,a,c⟩ := opposite b j
  have step : frame x (k+(j+1))=frame (frame x k) (j+1) := visit_add _ _ _ _ _
  refine ⟨d,?_⟩
  rw [step,(z.again _).here.read,((flipEither z b).again _).here.read]
  exact ⟨a,c⟩

/-- At 001 the raw A flip alone does not immediately rebuild the
auxiliary code. Nevertheless, the next full return is exactly the one
for 101. This tests A's influence on the first output as well. -/
theorem initialHigh (h : Live x (false,false,true)) :
    Live (frame (alter x false) 1) (update (true,false,true)) := by
  obtain ⟨l,p⟩ := changed h false
  rw [Three.step]
  refine ⟨Left l,act safe (present.other l) p ?_⟩
  decide +kernel

end Rule30.DoubleRelay.Reel.Three
