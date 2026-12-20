import Rule30.BobbinLogicReturnSampleCorners

/-! A fast path through the exact audit. If the actual zero-counter
execution makes each register unit phase-neutral, three whole-queue
comparisons suffice regardless of sweep duration. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Sample
open Action (act below rep history)
open Drift (Sends)
set_option Elab.async false

theorem actual (a : State) (h : Nat) :
    (history a h).length=h ∧
      a.write::act a.ones (history a h)=history a h++[(turns a h).write] := by
  induction h generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih =>
    obtain ⟨k,e⟩ := ih (turn a)
    rw [history,List.length_cons,k,act,Nat.add_comm h 1,turns.add,List.cons_append]
    exact ⟨rfl,congrArg (List.cons _) e⟩

def Frame.idle (a : Frame) (s : Tape) : Bool :=
  let p := act a.left s
  let q := act a.middle p
  decide (act a.first p=p ∧ act a.second q=q)

def Frame.image (a : Frame) (s : Tape) (d : Digit) : Frame :=
  let p := act a.left s
  let q := act a.middle p
  ⟨d,below a.left s,below a.first p,below a.middle p,below a.second q,below a.right q⟩

theorem route {a : Frame} {s : Tape} {d : Digit}
    (e : a.write::act (a.load 0 0).ones s=s++[d]) (g : a.idle s=true) (x y : Nat) :
    turns (a.load x y) s.length=(a.image s d).load x y := by
  simp only [Frame.idle,decide_eq_true_eq] at g
  have f := Affine.multiply g.1 (Stack.count x)
  have k := Affine.multiply g.2 (Stack.count y)
  have m : Sends s (a.load x y).ones (act (a.load 0 0).ones s)
      ((a.image s d).load x y).ones := by
    simp only [Frame.load,Frame.image,show Stack.count 0=0 by rfl,show ∀w,rep w 0=[] from
      fun _ => rfl,List.append_nil,Action.below.product,Action.append,f.1,f.2,k.1,k.2,
      Sends,and_self]
  have p := Scale.closes (p:=a.write) (q:=d) (i:=s) (a:=(a.load x y).ones)
    (by rw [m.1];exact e)
  rw [m.2] at p
  exact p

def idle (a : Frame) (h : Nat) := a.idle (history (a.load 0 0) h)

theorem sameForm {a : Frame} {h : Nat} (g : idle a h=true) :
    ∃b : Frame,∀x y,turns (a.load x y) h=b.load x y := by
  have f := actual (a.load 0 0) h
  refine ⟨a.image (history (a.load 0 0) h) (turns (a.load 0 0) h).write,fun x y => ?_⟩
  have r := route (a:=a) f.2 g x y
  rw [f.1] at r
  exact r

def three (a b : Frame) (h : Nat) : Bool :=
  decide (turns (a.load 0 0) h=b.load 0 0 ∧
    turns (a.load 1 0) h=b.load 1 0 ∧ turns (a.load 0 1) h=b.load 0 1)

theorem small {a b : Frame} {h : Nat} (g : idle a h=true) :
    three a b h=true ↔ ∀x y,turns (a.load x y) h=b.load x y := by
  rw [three,decide_eq_true_eq]
  refine ⟨?_,fun e => ⟨e 0 0,e 1 0,e 0 1⟩⟩
  obtain ⟨c,t⟩ := sameForm g
  simp only [t]
  exact fun e => corners e.1 e.2.1 e.2.2

def quick (a b : Frame) (h : Nat) := if idle a h then three a b h else check a b h

theorem quick_eq (a b : Frame) (h : Nat) : quick a b h=check a b h := by
  unfold quick
  split
  next e => exact Bool.eq_iff_iff.mpr ((small e).trans checked.symm)
  next => rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Sample
