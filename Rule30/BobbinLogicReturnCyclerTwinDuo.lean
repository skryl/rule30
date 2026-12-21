import Rule30.BobbinLogicReturnCyclerTwinCheck

/-!
Two populations can change **both** units as well as all three
connecting words. Four whole-word checks infer the phase histories
at the internal cuts, including neutrality of every repeated block.
The comparisons permit a normalization sweep at the destination.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Action (rep act below)
set_option Elab.async false

variable {a b c d u v s t : Tape}

def EqAt (a u b c v d : Tape) (n : Nat) :=
  send 0 (a++rep u n++b)=send 0 (c++rep v n++d)

theorem displacement (h : EqAt a u b c v d 0)
    (i : EqAt a u b c v d 1) : Branch.jump u=Branch.jump v := by
  have j := congrArg State.write i
  rw [Twist.phases a u b 1,Twist.phases c v d 1,h] at j
  simp only [rep,List.append_nil] at j
  exact (show ∀p q r : Digit, p+q=p+r → q=r by decide) _ _ _ j

theorem sameJump (j : Branch.jump u=Branch.jump v) (n : Nat) :
    Branch.jump (rep u n)=Branch.jump (rep v n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Branch.jump at j ih ⊢
    rw [rep,rep,Affine.join,Affine.join,j,ih]

theorem interpolate (h : EqAt a u b c v d 0) (i : EqAt a u b c v d 1) (n : Nat) :
    EqAt a u b c v d n := by
  have j := displacement h i
  have e := congrArg State.ones h
  have f := congrArg State.ones i
  rw [Twist.items,Twist.items] at e f
  apply (show ∀x y : State,x.write=y.write → x.ones=y.ones → x=y from
    by rintro ⟨_,_⟩ ⟨_,_⟩ p q; simp_all)
  · rw [Twist.phases a u b n,Twist.phases c v d n,h,sameJump j]
  · rw [Twist.items,Twist.items]
    have k := Twist.follow u b (send 0 a).write
    rw [j] at k
    exact Twist.extend k (Twist.follow v d _) e f n

theorem cancel (e : act c a=act c b) : a=b := by
  have k : b.length=a.length := by
    rw [←Action.length c b,←e,Action.length]
  have f := (Action.inverse c a a.length rfl).1
  have g := (Action.inverse c b a.length k).1
  rw [Action.append,e,←Action.append,g] at f
  exact f.symm

theorem quiet (h : act (a++rep u 0++b) s=t)
    (j : act (a++rep u 1++b) s=t) : act u (act a s)=act a s := by
  have e := j.trans h.symm
  simp only [rep,List.append_nil,Action.append] at e
  exact cancel e

theorem separate (e : act u (act a s)=act a s) (b : Tape) (n : Nat) :
    act (a++rep u n++b) s=act b (act a s) ∧
    below (a++rep u n++b) s =
      below a s++rep (below u (act a s)) n++below b (act a s) := by
  have j := Scale.copies ⟨e,rfl⟩ n
  rw [Action.below.product,Action.below.product,Action.append,Action.append,j.1,j.2]
  exact ⟨rfl,rfl⟩

/-- On a terminal branch only the outgoing history is needed. -/
def Point (live : Bool) (s t a b : Tape) :=
  act a s=t ∧ (live=true → send 0 (below a s)=send 0 b)

instance (live : Bool) (s t a b : Tape) : Decidable (Point live s t a b) := by
  unfold Point
  infer_instance

variable {live : Bool}

theorem row
    (h : Point live s t (a++rep u 0++b) (c++rep v 0++d))
    (j : Point live s t (a++rep u 1++b) (c++rep v 1++d))
    (n : Nat) : Point live s t (a++rep u n++b) (c++rep v n++d) := by
  have z := separate (quiet h.1 j.1) b
  refine ⟨(z n).1.trans ((z 0).1.symm.trans h.1),fun e => ?_⟩
  have f := h.2 e
  have g := j.2 e
  rw [(z 0).2] at f
  rw [(z 1).2] at g
  rw [(z n).2]
  exact interpolate f g n

structure Frame where
  front : Tape
  west : Tape
  middle : Tape
  east : Tape
  last : Tape

def word (f : Frame) (x y : Nat) :=
  f.front++rep f.west x++f.middle++rep f.east y++f.last

variable {f g : Frame} {x y : Nat}

theorem across (h : Point live s t (word f 0 y) (word g 0 y))
    (j : Point live s t (word f 1 y) (word g 1 y))
    (n : Nat) : Point live s t (word f n y) (word g n y) := by
  have i (a : Frame) (k : Nat) :
      word a k y=a.front++rep a.west k++(a.middle++rep a.east y++a.last) :=
    by simp only [word,List.append_assoc]
  rw [i,i] at h j ⊢
  exact row h j n

theorem along (h : Point live s t (word f x 0) (word g x 0))
    (j : Point live s t (word f x 1) (word g x 1))
    (n : Nat) : Point live s t (word f x n) (word g x n) :=
  row h j n

def samples (live : Bool) (s t : Tape) (f g : Frame) :=
  ∀ i j : Fin 2, Point live s t (word f i.val j.val) (word g i.val j.val)

instance (live : Bool) (s t : Tape) (f g : Frame) :
    Decidable (samples live s t f g) := by unfold samples;infer_instance

theorem full :
    samples live s t f g ↔ ∀ x y, Point live s t (word f x y) (word g x y) :=
  ⟨fun h n m => along (across (h 0 0) (h 1 0) n) (across (h 0 1) (h 1 1) n) m,
    fun h n m => h n.val m.val⟩

/-- Two affine changes of population with no change in order. -/
def adjust (f : Frame) (m i n j : Nat) : Frame :=
  ⟨f.front,rep f.west m,rep f.west i++f.middle,rep f.east n,rep f.east j++f.last⟩

theorem adjusted (f : Frame) (m i n j x y : Nat) :
    word (adjust f m i n j) x y=word f (m*x+i) (n*y+j) := by
  simp only [word,adjust,rep.add,rep.mul,List.append_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
