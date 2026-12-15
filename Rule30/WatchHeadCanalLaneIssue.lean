import Rule30.WatchHeadCanalLaneResult

/-! The freshly written 1 can be identified before the zero
deletion. This uses the same comparison as the late edit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)

def issued (m : Nat) := P m*385
def remaining (m : Nat) := P m*3160

variable (m n : Nat)

theorem issueTime : issued m+P m*24=parent m ∧ issued m+remaining m=T m := by
  unfold issued remaining parent T
  omega

private theorem written :
    High (run (board m n true) (issued m)) (root m n+↑(issued m)) 0 0xc399 :=
  ((seedHigh m n).sample m 385 0 (by decide) (by decide) points.2.2.2.2.2.1).absolute

theorem receipt :
    let c := live m n
    c.parse (c.row 385) 3 [false,true]=true ∧
    c.parse (c.row 257) 3 [false,false]=true ∧
    c.row 385 (c.tap 7)=true ∧ c.row 257 (c.tap 7)=false ∧
    trial (run c.x (issued m)) (c.tap 7+↑(issued m)) (c.row 257 (c.tap 7))=
      edit m n 7 (issued m) := by
  intro c
  have p : c.row 385 (c.tap 7)=true := by
    change frame (board m n true) (issued m) ((live m n).tap 7)=true
    rw [frame,(pins m n).2.2.1,
      show root m n+7+↑(issued m)=root m n+↑(issued m)+↑(7:Nat) by omega,written]
    decide +kernel
  have v := ((passed m n).2.2.2.2 0).1
  rw [Ruler.origin,Ruler.origin] at v
  have q : c.row 257 (c.tap 7)=false := by
    have d : c.row 257 (c.tap 7)≠c.row 385 (c.tap 7) := Ne.symm v
    rw [Bool.eq_not_of_ne d,p];rfl
  refine ⟨(passed m n).1,(passed m n).2.1,p,q,?_⟩
  have h : run (board m n true) (issued m) (c.tap 7+↑(issued m))=true := p
  change trial (run (board m n true) (issued m)) (c.tap 7+↑(issued m)) _ =
    flip (run (board m n true) (issued m)) (c.tap 7+↑(issued m))
  rw [flip,q,h]
  rfl

set_option exponentiation.threshold 40000
set_option maxHeartbeats 2000000
set_option Elab.async false

private theorem fromIssue :
    valid 0xc319 ∧ seen 0xc319 span 0xc319 ∧ seen 0xc319 20016 0x9a9c := by decide +kernel

theorem removeIssue :
    run (edit m n 7 (issued m)) (remaining m) (station m n+13)=false ∧
    ¬(live m n).Mark 2 1 (damage m n 7 (issued m) (remaining m)) := by
  refine ⟨?_,unmarked m n (issueTime m).2 (by decide)⟩
  have h : High (edit m n 7 (issued m)) (root m n+↑(issued m)) 0 0xc319 := by
    rw [edit,(pins m n).2.2.1,show root m n+7+↑(issued m)=root m n+↑(issued m)+↑(7:Nat) by omega]
    exact (written m n).change (j:=7) (by decide)
  have q := (h.reading fromIssue.1 fromIssue.2.1 m 3160 1
    (by decide) (by decide) fromIssue.2.2).absolute 0
  rw [←remaining,show root m n+↑(issued m)+↑(remaining m)+↑(0:Nat)=station m n+13 by
      unfold root;have := issueTime m;omega] at q
  exact q.trans (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
