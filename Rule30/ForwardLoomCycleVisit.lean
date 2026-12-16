import Rule30.ForwardLoomCycleCode

/-! At each visit the stationary register holds the parity of the
number of populated preceding commands. The clock counts physical
groups while the source counts the two or four actual commands
they consume. -/
namespace Rule30.ForwardLoom.Cycle
open Seam Watched.Control

def odd (k : Nat) := decide (k%2=1)
def position (u : Word) := 54*u.length
def latchAt (u : Word) := position u+18
def incoming (X : Row) : Word := if X 0 then [] else [X 2,X 3]

theorem stepOdd (i : Nat) : odd (i+1)=(!odd i) := by
  unfold odd
  rcases show i%2=0 ∨ i%2=1 by omega with e|e
  · rw [show (i+1)%2=1 by omega,e];rfl
  rw [show (i+1)%2=0 by omega,e];rfl

variable {u : Word} {q : Bool} {n : Nat} (h : Prefix u q n)
include h

theorem status : (q ^^ odd u.length)=odd n := by
  rw [h.parity,odd,odd]
  rcases show u.length%2=0 ∨ u.length%2=1 by omega with a|a <;>
    rcases show n%2=0 ∨ n%2=1 by omega with b|b <;>
    rw [show (u.length+n)%2=(u.length%2+n%2)%2 by omega,a,b] <;> rfl

theorem station :
    ∃x,low (home (q ^^ odd u.length)) x ∧
      ∀v,Route (input (u++v)) (27*u.length) (scan (odd u.length) v x) := by
  induction h with
  | empty => exact ⟨_,startValue,fun _ => Route.refl _⟩
  | @snoc u q n c h e ih =>
    obtain ⟨x,g,t⟩ := ih
    let o := odd u.length
    let y := Store.feed (Cycle.frame o c) x
    rw [List.length_append,List.length_singleton,stepOdd,Nat.mul_succ]
    refine ⟨y,(stepFrame o e g).2,fun v => ?_⟩
    rw [List.append_assoc,List.singleton_append]
    apply (t _).join
    rw [readHead]
    exact Walk.motion (stepFrame o e) (rhythmFrame _ _) (size _ _) g _

theorem track (v : Word) :
    let X := run (input (u++v)) (Cycle.position u)
    Tour X (odd n) ∧
    east (run X 18)=[false,if arg v then q else odd n,false,true] ∧
    Offer (run X 22) q (arg v) := by
  obtain ⟨x,g,t⟩ := station h
  dsimp only
  rw [Cycle.position,show 54*u.length=2*(27*u.length) by omega,(t v).eq,readHead,←status h]
  exact outputFrame g _ _

theorem emission (v : Word) :
    let w := u++v
    let t := age w u n
    let X := run (input w) (Cycle.date u.length)
    (after (start w) t).tape=(entry q v n).tape ∧
    X 0=(!arg v) ∧
    incoming X=issued (after (start w) (4*u.length)) ∧
    output X=issued (after (start w) (whereAt w u.length)) := by
  have a := (track h v).2.2
  have d : Cycle.date u.length=Cycle.position u+22 := rfl
  dsimp only
  rw [d,run_add,←h.position v,Seam.combine,(h.path v).same,raw_issue]
  refine ⟨rfl,a.1,?_,?_⟩
  · rw [incoming,a.1,show v.head?.getD true=arg v from rfl]
    cases z : arg v
    · rfl
    have j := a.2.2 z
    simp only [east,List.cons.injEq,and_true] at j
    rw [j.2.1,j.2.2.1]
    rfl
  rw [a.2.1]
  cases v with
  | nil => exact (issue q (pile n)).symm
  | cons c v =>
    cases c
    · cases q <;> rfl
    exact (issue q (Seam.pad++train v++pile n)).symm

theorem atLatch (v : Word) :
    let o := odd u.length
    ∃x,low (ready o q (arg v)) x ∧
      Route (input (u++v)) (27*u.length+9)
        (Recall.line (tail o (arg v)) (afterFrame o v) x) := by
  obtain ⟨x,g,t⟩ := station h
  obtain ⟨y,m,e⟩ := gate g (arg v) (afterFrame (odd u.length) v)
  refine ⟨y,m,(t v).join ?_⟩
  rw [readHead];exact e

end Rule30.ForwardLoom.Cycle
