import Rule30.DoubleRelayBobbinTrackQuietSparePlate

/-! A vacant slot lets one of the next two marks control the result
with the opposite polarity. No assumption is made on the remaining
upper half-line. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
set_option Elab.async false

structure Slot (x : Row) (a : Int) (m : Nat) (b : Bool) : Prop where
  lower : x a=true
  neighbor : x (a+1)=false
  data : x (a+2)=b
  blank : ∀i,a+2<i → i<a+↑(distance m) → x i=false

def vote (b u v w : Bool) := if b then u else !u && (v || w)

def pulse (x : Row) (a : Int) (m : Nat) (b : Bool) :=
  vote b (x (a+↑(distance m))) (x (a+↑(distance m)+1)) (x (a+↑(distance m)+2))

variable {x : Row} {a : Int} {m : Nat} {b : Bool}

theorem Slot.prepare (h : Slot x a m b) (u : x (a+↑(distance m))=true) : Ready x a m b :=
  ⟨h.lower,h.neighbor,h.data,h.blank,u⟩

theorem Slot.memory (h : Slot x a m b) (s : Nat) (l : s≤2*m+1 ∨
    (s≤2*m+2 ∧ x (a+↑(distance m))=false)) :
    atRay x a s 0= !phase b s ∧ atRay x a s 1=phase b s ∧ atRay x a s 2=b := by
  let y : Row := fun i => if i<a+↑(distance m) then x i else decide (i=a+↑(distance (m+1)))
  have r : Ready y a (m+1) b := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [show y a=x a by exact if_pos (by unfold distance;omega),h.lower]
    · unfold y
      rw [if_pos (by unfold distance;omega),h.neighbor]
    · unfold y
      rw [if_pos (by unfold distance;omega),h.data]
    · intro i d e
      unfold y
      split
      next g => exact h.blank _ d g
      exact decide_eq_false (by omega)
    unfold y
    rw [if_neg (by unfold distance;omega),decide_eq_true rfl]
  have e (i : Int) (li : i≤2) : atRay x a s i=atRay y a s i := by
    apply light_cone
    intro j _ u
    unfold y
    split
    next => rfl
    next p =>
      have d : j=a+↑(distance m) := by unfold distance at *;omega
      rw [d,decide_eq_false (by unfold distance;omega)]
      exact (l.resolve_left (by unfold distance at *;omega)).2
  rw [e _ (by decide),e _ (by decide),e _ (by decide)]
  exact r.memory s (by omega)

private theorem untouched {z : Int} (e : ∀i,a+2<i → i<z → x i=false)
    (s : Nat) (j : Int) (l : a+↑s+2<j) (u : j+↑s<z) : run x s j=false := by
  induction s generalizing j with
  | zero => exact e _ (by omega) (by omega)
  | succ s ih =>
    rw [run,Rule30.step,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
      ih _ (by omega) (by omega)]
    rfl

private theorem carries {z : Int} (e : ∀i,a+2<i → i<z → x i=false)
    (s : Nat) (l : a+2*↑s+2<z) : run x s (z-↑s)=x z := by
  induction s with
  | zero => simp [run]
  | succ s ih =>
    rw [run,Rule30.step,untouched e _ _ (by omega) (by omega),untouched e _ _ (by omega)
      (by omega),show z-↑(s+1:Nat)+1=z-↑s by omega,ih (by omega)]
    simp [localRule]

theorem Slot.signal (h : Slot x a m b) (u : x (a+↑(distance m))=false) :
    atRay x a (2*m+2) 3=x (a+↑(distance m)+1) ∧
    (atRay x a (2*m+2) 3 || atRay x a (2*m+2) 4)=
      (x (a+↑(distance m)+1) || x (a+↑(distance m)+2)) := by
  have e (i : Int) (l : a+2<i) (d : i<a+↑(distance m)+1) : x i=false := by
    by_cases t : i<a+↑(distance m)
    · exact h.blank _ l t
    rwa [show i=a+↑(distance m) by omega]
  have g : atRay x a (2*m+2) 3=x (a+↑(distance m)+1) := by
    rw [atRay,show a+↑(2*m+2:Nat)+3=a+↑(distance m)+1-↑(2*m+2:Nat) by unfold distance;omega]
    exact carries e _ (by unfold distance;omega)
  refine ⟨g,?_⟩
  rw [g]
  cases w : x (a+↑(distance m)+1)
  · have d (i : Int) (l : a+2<i) (q : i<a+↑(distance m)+2) : x i=false := by
      by_cases t : i<a+↑(distance m)+1
      · exact e _ l t
      rwa [show i=a+↑(distance m)+1 by omega]
    rw [Bool.false_or,Bool.false_or,atRay,
      show a+↑(2*m+2:Nat)+4=a+↑(distance m)+2-↑(2*m+2:Nat) by unfold distance;omega]
    exact carries d _ (by unfold distance;omega)
  simp

theorem Slot.empty (h : Slot x a m b) (u : x (a+↑(distance m))=false) :
    atRay x a (2*m+3) 0= !b ∧ atRay x a (2*m+3) 1=(b || x (a+↑(distance m)+1)) ∧
    atRay x a (2*m+3) 2=(b ^^ (x (a+↑(distance m)+1) || x (a+↑(distance m)+2))) := by
  have e := h.memory (2*m+2) (Or.inr ⟨Nat.le_refl _,u⟩)
  simp only [phase,decide_eq_false (show (2*m+2)%2≠1 by omega),Bool.and_false,Bool.not_false] at e
  have f := h.signal u
  rw [next (2*m+2),next (2*m+2),next (2*m+2)]
  change localRule _ (atRay x a (2*m+2) 1) (atRay x a (2*m+2) 2)=_ ∧
    localRule _ (atRay x a (2*m+2) 2) (atRay x a (2*m+2) 3)=_ ∧
    localRule _ (atRay x a (2*m+2) 3) (atRay x a (2*m+2) 4)=_
  rw [e.1,e.2.1,e.2.2,localRule,localRule,localRule,f.2,f.1]
  simp

theorem Slot.result (h : Slot x a m b) :
    atRay x a (duration m) 0= !pulse x a m b := by
  unfold pulse vote
  cases e : x (a+↑(distance m))
  · have f := h.empty e
    rw [duration,next (2*m+3),show (0:Int)+1=1 by decide,show (0:Int)+2=2 by decide,
      f.1,f.2.1,f.2.2,localRule]
    cases b <;> cases x (a+↑(distance m)+1) <;> cases x (a+↑(distance m)+2) <;> decide
  rw [(h.prepare e).read]
  cases b <;> simp

theorem Slot.aperture (h : Slot x a m b) : ∀s<duration m,
    (atRay x a s 0 || atRay x a s 1)=true ∧ (s%2=0 → atRay x a s 0=true) := by
  cases e : x (a+↑(distance m))
  · intro s l
    unfold duration at l
    rcases (show s≤2*m+2 ∨ s=2*m+3 by omega) with g|rfl
    · have d := h.memory s (Or.inr ⟨g,e⟩)
      rw [d.1,d.2.1]
      constructor
      · cases phase b s <;> decide
      intro f
      simp [phase,f]
    rw [(h.empty e).1,(h.empty e).2.1]
    exact ⟨by cases b <;> simp,fun a => by omega⟩
  exact (h.prepare e).aperture

theorem Slot.shield {n : Nat} (h : Slot x (entry m n) m b) : Shield m n x :=
  h.aperture

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
