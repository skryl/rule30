import Rule30.RingReleaseLink

/-! The two simultaneous carry states certify one station in context.
No agreement outside this station is needed, except its incoming pair.
The second scan can receive either value at the first scan's output. -/
namespace Rule30.RingRelease.Link
open RingScan Carry
set_option Elab.async false
set_option maxHeartbeats 1100000

def pair (x y : Tape) (i : Nat) : Pair := (state x i,state y i)
def Block (x : Tape) (p : Nat) (w : Word) := ∀ i<w.length,x (p+i)=tape w i
def Same (x y : Tape) (p n : Nat) := ∀ i<n,y (p+i)=scan x (p+i)

variable {x y : Tape} {p : Nat} {w : Word}

theorem walkAt (e : Block x p w) (d : Same x y p w.length) :
    pair x y (p+w.length)=walk (pair x y p) w := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    have h : x p=b := e 0 (by simp)
    have r : Block x (p+1) w := by
      intro i l
      rw [show p+1+i=p+(i+1) by omega,e _ (by simp;omega),tape,List.getElem?_cons_succ]
      rfl
    have s : Same x y (p+1) w.length := by
      intro i l
      rw [show p+1+i=p+(i+1) by omega,d _ (by simp;omega)]
    have t : y p=scan x p := d 0 (by simp)
    have a : pair x y (p+1)=advance (pair x y p) b := by
      rw [pair,state,state,t,scan,state,h];rfl
    rw [List.length_cons,show p+(w.length+1)=p+1+w.length by omega,ih r s,a]
    rfl

theorem split {u : Word} (e : Block x p (w++u)) :
    Block x p w ∧ Block x (p+w.length) u := by
  constructor
  · intro i l
    rw [e _ (by simp;omega),tape,List.getElem?_append_left l];rfl
  intro i l
  rw [Nat.add_assoc,e _ (by simpa using l),tape,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rfl

theorem station {s : Slot} {v : Bool} (e : Block x p (record s))
    (a : pair x y p=inbox v)
    (b : Same x y p 13) (c : Same x y (p+14) 8) :
    scan x (p+13)=product s.data ∧
    scan y (p+13)=(y (p+13) ^^ v) ∧
    pair x y (p+22)=inbox (s.op.eval v (y (p+13))) := by
  obtain ⟨r,t⟩ := split e
  obtain ⟨u,w⟩ := split r
  have k : pair x y (p+13)=waiting v (product s.data) :=
    (walkAt u b).trans (by rw [a, compute])
  have i : x (p+13)=true := w 0 (by simp)
  have m : pair x y (p+14)=supplied v (product s.data) (y (p+13)) := by
    have l : state x (p+13)=digit (!product s.data) := congrArg Prod.fst k
    have h : state y (p+13)=digit v := congrArg Prod.snd k
    change ((state x (p+13)).next (x (p+13)),(state y (p+13)).next (y (p+13)))=_
    rw [l,h,i,write];rfl
  have h : state x (p+14)=stored (product s.data) := congrArg Prod.fst m
  have j : state y (p+14)=(digit v).next (y (p+13)) := congrArg Prod.snd m
  have f : Block x (p+14) s.op.word := t
  refine ⟨?_,?_,?_⟩
  · rw [scan,h,value]
  · rw [scan,j,(signal _ _).1];cases v <;> rfl
  have g := walkAt f (y:=y) (by rw [gateWidth];exact c)
  rw [gateWidth,m,operate] at g
  exact g

end Rule30.RingRelease.Link
