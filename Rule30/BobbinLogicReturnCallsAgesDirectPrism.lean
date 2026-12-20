import Rule30.BobbinLogicReturnCallsAgesDirectMobile
import Rule30.BobbinLogicTailPulse

/-! Exact normalized test for a divider and multiplier with a returning
middle. The two histories can have arbitrary positive length. A call
may deposit copies of the passive unit from the middle. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism
open Action (act below rep)
open Tail.Pulse (profile emit many reduce)
set_option Elab.async false

/-- The middle has the same inlet as the divider. The multiplier
receives its exit phases, including the middle's cursor displacement. -/
def route : Tape → Tape → State → State → State → State → State → State → Prop
  | [],[],x,m,y,b,n,v => x=b ∧ m=n ∧ y=v
  | p::s,q::t,x,m,y,b,n,v =>
    p+x.write=p ∧ p+m.write=q ∧ q+y.write=q ∧
    route s t (profile (emit x p)) (profile (emit m p)) (profile (emit y q)) b n v
  | _,_,_,_,_,_,_,_ => False

theorem path (s t u m v b n z : Tape) :
    (SendsTo s u s b ∧ SendsTo s m t n ∧ SendsTo t v t z) ↔
    route s t (profile u) (profile m) (profile v) (profile b) (profile n) (profile z) := by
  induction s generalizing t u m v with
  | nil =>
    cases t
    · simp [SendsTo,act,below,route,Same,profile]
    simp [SendsTo,act,route]
  | cons p s ih =>
    cases t with
    | nil => simp [SendsTo,act,route]
    | cons q t =>
      rw [route,←ih]
      simp only [SendsTo,act,below,Tail.Pulse.emitted,List.cons.injEq]
      simp only [and_assoc,and_left_comm,and_comm]

def finish (m v : State) (a : Nat) : State :=
  ⟨m.write,m.ones++Normal.move m.write (rep v.ones a)⟩

theorem terminal (m v : Tape) (a : Nat) (h : root v=0) :
    profile (m++rep v a)=finish (profile m) (profile v) a := by
  have g := stable a h
  have e : send (root m) (rep v a)=⟨root m,Normal.move (root m) (rep (image v) a)⟩ := by
    have r : root (rep v a)=0 := congrArg State.write g
    have z : image (rep v a)=rep (image v) a := congrArg State.ones g
    rw [translate,r,z,show ∀i : Digit,i+0=i by decide]
  rw [profile,send.append]
  unfold root at e
  rw [e];rfl

theorem five (u : Tape) :
    profile (rep u 5)=⟨0,many (profile u) 0 5⟩ := by
  refine state ?_ (Tail.Pulse.expand u 0 5)
  have m : ∀p : Digit, (send p (rep u 5)).write=p := by
    intro p
    simp only [rep,send.append,pre,send.nil,Tail.Pulse.emitted u]
    exact (show ∀i j : Digit,i+j+j+j+j+j=i by decide) _ _
  exact m 0

def transition (s t : Tape) (u m v b n z : State) (a : Nat) :=
  route s t ⟨0,many u 0 5⟩ m v b (finish n z a) ⟨0,rep z.ones 5⟩

/-- All three words may change between calls. -/
theorem transfer (s t u m v b n z : Tape) (a : Nat) (h : root z=0) :
    (SendsTo s (rep u 5) s b ∧ SendsTo s m t (n++rep z a) ∧ SendsTo t v t (rep z 5)) ↔
    transition s t (profile u) (profile m) (profile v) (profile b) (profile n) (profile z) a := by
  rw [path,five,terminal _ _ _ h,Tail.Pulse.five _ h]
  rfl

def together (s t : Tape) (u m v : State) (a : Nat) :=
  route s t ⟨0,many u 0 5⟩ m v u (finish m v a) ⟨0,rep v.ones 5⟩

/-- This includes arbitrary sharing of a deposited digit between the
middle and the terminal, whose own constraints are left open. -/
theorem joint (s t u m v : Tape) (a : Nat) (h : root v=0) :
    (SendsTo s (rep u 5) s u ∧ SendsTo s m t (m++rep v a) ∧ SendsTo t v t (rep v 5)) ↔
    together s t (profile u) (profile m) (profile v) a := by
  rw [path,five,terminal _ _ _ h,Tail.Pulse.five _ h]
  rfl

/-- Three independently normalized rows need just two relative offsets.
The first phase at the middle is free and both other phases follow. -/
theorem relative (u m v : State) (p i j k : Digit) (r : Nat) :
    many (reduce u i) (p+j+(i-j)) r=many u p r ∧
    emit (reduce m j) (p+j)=emit m p ∧
    emit (reduce v k) (p+j+(k-j+m.write))=emit v (p+m.write) := by
  rw [show ∀p i j : Digit,p+j+(i-j)=p+i by decide,Tail.Pulse.cancelCopies,
    Tail.Pulse.cancel,show ∀p j k d : Digit,p+j+(k-j+d)=p+d+k by decide,
    Tail.Pulse.cancel]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism
