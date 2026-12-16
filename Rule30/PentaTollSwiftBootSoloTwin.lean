import Rule30.PentaTollSwiftBootSoloOrder

/-! Three consecutive contacts of the held register suffice to
emit an increment of two. Take the first contact literally. Each
of the next two contacts contributes a symbol only if high. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Twin
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Packet (Has evolve)
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1300000

theorem second {x y : Row} {b : Bool}
    (e : Five.Held x y (Eye.state false b)) : run x 2 4=(!b) := by
  have f : Has x 0 8 (Five.packet (Eye.state false b)) := e.data
  have r := f.after (m:=4) 2 (by decide)
  refine (r 2 (by decide)).symm.trans ?_
  cases b <;> decide +kernel

theorem triple (p : Profile) (a : Bool) (w : List Bool) (j : Nat) :
    let x := p.raw a w
    run x (69537*j+344) 4=seen x j ∧ run x (69537*j+345) 4=(!(seen x j)) ∧
    run x (69537*j+346) 4=(!(seen x j)) := by
  refine ⟨(p.pulses _ _ _).1,(p.pulses _ _ _).2.1,?_⟩
  dsimp only
  rw [p.eastern,Profile.raw,p.installed,run_add _ (69537*j) 346,p.closed.orbit]
  have u := second (b:=Attach.iterate p.tape 69537 (Attach.input a w) j 0)
    (warm p.tape false (Attach.iterate p.tape 69537 (Attach.input a w) j))
  rw [←run_add] at u
  exact u

def optional (b : Bool) := if b then [b] else []
def send (x : Row) (j : Nat) :=
  run x (69537*j+344) 4 ::
    (optional (run x (69537*j+345) 4)++optional (run x (69537*j+346) 4))
def push (b : Bool) := (Grow.expand b).flatMap Grow.expand
def Live (x : Row) := ∀j,send x j=push (seen x j)
def sent (x : Row) : Nat → List Bool
  | 0 => []
  | j+1 => sent x j++send x j

theorem live (p : Profile) (a : Bool) (w : List Bool) : Live (p.raw a w) := by
  intro j
  have h := triple p a w j
  rw [send,h.1,h.2.1,h.2.2]
  cases seen (p.raw a w) j <;> rfl

theorem earlier (j : Nat) :
    69537*j<69537*j+344 ∧ 69537*j+346<69537*(j+1) := by omega

theorem word (m n : Nat) : (Grow.word (m+2*n)).flatMap push=Grow.word (m+2*(n+1)) := by
  unfold push
  rw [←List.flatMap_assoc,Grow.grow,Grow.grow,show m+2*n+1+1=m+2*(n+1) by omega]

def pair (a b : Nat) := Grow.word a++Grow.word b
def step (a b n : Nat) := pair (a+2*n) (b+2*n)
def size (a b n : Nat) := a+b+4*n+2

theorem count (a b n : Nat) : (step a b n).length=size a b n := by
  rw [step,pair,List.length_append,Grow.size,Grow.size,size];omega

theorem update (a b n : Nat) : (step a b n).flatMap push=step a b (n+1) := by
  rw [step,pair,List.flatMap_append,word,word]
  rfl

theorem output {x : Row} (h : Live x) (k n : Nat) :
    sent x (k+n)=sent x k++(segment (seen x) k n).flatMap push := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [←Nat.add_assoc,sent,ih,h,FIFO.merge _ _ n 1,List.flatMap_append,List.append_assoc]
    simp [segment]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Twin
