import Rule30.BobbinLogicReturnLatchFrame

/-! A concrete cyclic test instruction with a literal return on its
zero exit. The positive exit transfers the two counters to any ordinary
Stack controller. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Latch
open Sample (Frame Store)
open Stack (Banks)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

theorem again {a : Tape} (g : Idle a) (k : Nat) : turns ⟨0,a⟩ (2*k)=⟨0,a⟩ := by
  have z := Fifo.exact (Energy.literal 0 a) (2*k)
  obtain ⟨t,p⟩ := g.returns k
  rw [Fifo.read,p,t,Energy.install] at z
  exact z.symm

theorem forever {a : Tape} (g : Idle a) (e : a≠[]) : ¬drains ⟨0,a⟩ := by
  rintro ⟨k,b⟩
  have f := Sample.eventually b k
  rw [←Nat.two_mul,again g] at f
  exact e f

theorem left_zero (a : Banks) (y k : Nat) :
    turns ((left a).load 0 y) (2*k)=(left a).load 0 y :=
  again (left_idle a y) k

theorem right_zero (a : Banks) (x k : Nat) :
    turns ((right a).load x 0) (2*k)=(right a).load x 0 :=
  again (right_idle a x) k

def literal (a : Frame) (x y : Nat) := Energy.literal 0 (a.load x y).ones

theorem left_literal (a : Banks) (y k : Nat) :
    let w := literal (left a) 0 y
    line source w (stamp w (2*k))=w ∧ phase (stamp w (2*k))=0 :=
  (left_idle a y).returns k

theorem right_literal (a : Banks) (x k : Nat) :
    let w := literal (right a) x 0
    line source w (stamp w (2*k))=w ∧ phase (stamp w (2*k))=0 :=
  (right_idle a x).returns k

theorem left_halts (a : Banks) (x y : Nat) :
    (∃i,line source (literal (left a) x y) i=[]) ↔
      x≠0 ∧ drains ((ordinary a).load (x-1) y) := by
  rw [Fifo.halt,literal,Energy.install]
  change drains ((left a).load x y) ↔ _
  cases x with
  | zero =>
    have g : ¬drains ((left a).load 0 y) :=
      forever (left_idle a y) (Frame.present_at (left_present a) 0 y)
    simp [g]
  | succ x =>
    rw [Depth.drop _ 47,left_positive]
    simp

theorem right_halts (a : Banks) (x y : Nat) :
    (∃i,line source (literal (right a) x y) i=[]) ↔
      y≠0 ∧ drains ((ordinary a).load x (y-1)) := by
  rw [Fifo.halt,literal,Energy.install]
  change drains ((right a).load x y) ↔ _
  cases y with
  | zero =>
    have g : ¬drains ((right a).load x 0) :=
      forever (right_idle a x) (Frame.present_at (right_present a) x 0)
    simp [g]
  | succ y =>
    rw [Depth.drop _ 47,right_positive]
    simp

variable {Q : Type} {q r : Q} {f : Store Q} {a : Banks}

theorem left_check (start : f.frame q=left a) (next : f.frame r=ordinary a)
    (z : f.time q=2) (n : f.time q true=47) :
    Sample.ok f q (.decX r q)=true := by
  rw [Sample.ok,start,next,z,n,left_present,Bool.true_and,Bool.and_eq_true,
      Sample.fast,Sample.fast]
  constructor
  · intro x y
    rw [Frame.zeroX_eq]
    exact left_zero a y 1
  intro x y
  rw [Frame.moreX_eq]
  exact left_positive _ _ _

theorem right_check (start : f.frame q=right a) (next : f.frame r=ordinary a)
    (z : f.time q=2) (n : f.time q true=47) :
    Sample.ok f q (.decY r q)=true := by
  rw [Sample.ok,start,next,z,n,right_present,Bool.true_and,Bool.and_eq_true,
      Sample.fast,Sample.fast]
  constructor
  · intro x y
    rw [Frame.zeroY_eq]
    exact right_zero a x 1
  intro x y
  rw [Frame.moreY_eq]
  exact right_positive _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Latch
