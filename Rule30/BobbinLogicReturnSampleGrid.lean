import Rule30.BobbinLogicReturnSample

/-! Test both unbounded counters by checking a finite square of whole
queue equalities. No intermediate tape layout or clock is specified. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Sample
open Action (rep)
set_option Elab.async false

structure Frame where
  write : Digit
  left : Tape
  first : Tape
  middle : Tape
  second : Tape
  right : Tape

def Frame.load (a : Frame) (x y : Nat) : State :=
  ⟨a.write,a.left++rep a.first (Stack.count x)++a.middle++
    rep a.second (Stack.count y)++a.right⟩

def Frame.fixY (a : Frame) (y : Nat) : Rod :=
  ⟨a.write,a.left,a.first,a.middle++rep a.second (Stack.count y)++a.right⟩

def Frame.fixX (a : Frame) (x : Nat) : Rod :=
  ⟨a.write,a.left++rep a.first (Stack.count x)++a.middle,a.second,a.right⟩

theorem Frame.fixedY (a : Frame) (x y : Nat) : (a.fixY y).atCount x=a.load x y := by
  simp only [fixY,Rod.atCount,Rod.raw,load,List.append_assoc]

theorem Frame.fixedX (a : Frame) (x y : Nat) : (a.fixX x).atCount y=a.load x y := rfl

def points (h : Nat) := (2*h+2)/3+2

def Test (a b : Frame) (h : Nat) :=
  ∀x,x<points h → ∀y,y<points h → turns (a.load x y) h=b.load x y

theorem grid {a b : Frame} {h : Nat} (test : Test a b h) (x y : Nat) :
    turns (a.load x y) h=b.load x y := by
  let d := (2*h+2)/3
  have l : enough h d := by unfold enough d;omega
  rw [←Frame.fixedX,←Frame.fixedX]
  apply complete _ _ l _ y
  intro j e
  rw [Frame.fixedX,Frame.fixedX,←Frame.fixedY,←Frame.fixedY]
  apply complete _ _ l _ x
  intro i g
  rw [Frame.fixedY,Frame.fixedY]
  exact test _ (by unfold points d at *;omega) _ (by unfold points d at *;omega)

def check (a b : Frame) (h : Nat) : Bool :=
  (List.range (points h)).all fun x => (List.range (points h)).all fun y =>
    decide (turns (a.load x y) h=b.load x y)

theorem checked {a b : Frame} {h : Nat} :
    check a b h=true ↔ ∀x y,turns (a.load x y) h=b.load x y := by
  simp only [check,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  exact ⟨fun f => grid f,fun f x _ y _ => f x y⟩

def Frame.moreX (a : Frame) := {a with first:=rep a.first 5,middle:=a.first++a.middle}
def Frame.moreY (a : Frame) := {a with second:=rep a.second 5,right:=a.second++a.right}
def Frame.zeroX (a : Frame) := {a with first:=[]}
def Frame.zeroY (a : Frame) := {a with second:=[]}

theorem Frame.moreX_eq (a : Frame) (x y : Nat) : a.moreX.load x y=a.load (x+1) y := by
  simp only [moreX,load,Stack.count,Action.rep.back,Action.rep.mul,List.append_assoc]

theorem Frame.moreY_eq (a : Frame) (x y : Nat) : a.moreY.load x y=a.load x (y+1) := by
  simp only [moreY,load,Stack.count,Action.rep.back,Action.rep.mul,List.append_assoc]

theorem noUnit (n : Nat) : rep [] n=[] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih];rfl

theorem Frame.zeroX_eq (a : Frame) (x y : Nat) : a.zeroX.load x y=a.load 0 y := by
  simp only [zeroX,load,Stack.count,noUnit];rfl

theorem Frame.zeroY_eq (a : Frame) (x y : Nat) : a.zeroY.load x y=a.load x 0 := by
  simp only [zeroY,load,Stack.count,noUnit];rfl

def blank : Frame := ⟨0,[],[],[],[],[]⟩

theorem blank_eq (x y : Nat) : blank.load x y=⟨0,[]⟩ := by
  simp [blank,Frame.load,noUnit]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Sample
