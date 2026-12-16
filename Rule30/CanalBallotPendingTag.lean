import Rule30.CanalBallotPendingClock
import Rule30.CanalBallotPendingRead
import Rule30.CanalBallotPendingCycle

/-! Complete readings through first empty or forever, with the
same coordinates and times under either single-cell diagnostic. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
open Meter.Thirteen
open Poll (post)
set_option Elab.async false

def date (k : Nat) := if k<24 then tick k else
  258*((k-24)/3)+(if (k-24)%3=0 then 162 else if (k-24)%3=1 then 195 else 258)

def tape (x : Row) (b : Int) (k : Nat) :=
  if k<24 then generatedTape (window x b) k else
  let s := b-82-82*↑((k-24)/3)
  if (k-24)%3=0 then pairRead x s else if (k-24)%3=1 then oneRead x s else twoRead x s

def read (y : Nat → Row) (b : Int) (k : Nat) := tape (y (date k)) b k

variable {x : Row} {b : Int} {p q c u v : Bool} {k n m : Nat}

theorem increasing (k : Nat) : date k<date (k+1) := by
  by_cases g : k<24
  · exact (show ∀j : Fin 24,date j.val<date (j.val+1) by decide) ⟨k,g⟩
  unfold date
  repeat' first | omega | split

theorem Seed.suffix (h : Seed x b p q c) (a : admissible u v=true)
    (r : active p q c u v=true) (l : 24≤k) :
    read (path x (b-41) u v) b k=(expected p q c u v k).tape := by
  let n := (k-24)/3
  obtain ⟨i,j,m⟩ := h.remote a r n
  have g := cycle r (n+1)
  have z := cycle r (n+2)
  rw [read,date,if_neg (by omega),tape,if_neg (by omega)]
  change (if (k-24)%3=0 then _ else _) = _
  by_cases w : (k-24)%3=0
  · simp only [if_pos w,show 258*((k-24)/3)+162=162+258*n by unfold n;omega]
    exact i.trans (by rw [show k=21+3*(n+1) by unfold n;omega,g.2.1])
  by_cases f : (k-24)%3=1
  · simp only [if_neg w,if_pos f,show 258*((k-24)/3)+195=195+258*n by unfold n;omega]
    exact j.trans (by rw [show k=22+3*(n+1) by unfold n;omega,g.2.2])
  simp only [if_neg w,if_neg f,show 258*((k-24)/3)+258=258+258*n by unfold n;omega]
  exact m.trans (by rw [show k=20+3*(n+2) by unfold n;omega,z.1])

theorem Seed.display (h : Seed x b p q c) (a : admissible u v=true)
    (k : Nat) (d : Covers p q c u v k) :
    read (path x (b-41) u v) b k=(expected p q c u v k).tape := by
  by_cases l : k<24
  · rw [read,date,if_pos l,tape,if_pos l]
    exact h.small a d l
  have j := Pending.small p q c u
  exact h.suffix a (d.resolve_left (by omega)) (by omega)

theorem Seed.firstEmpty (h : Seed x b p q c) (a : admissible u v=true)
    (r : active p q c u v=false) :
    FirstAt (fun k => read (path x (b-41) u v) b k=[]) (limit p q c u) := by
  constructor
  · dsimp only
    rw [h.display a _ (.inl (by omega))]
    exact (done r).1
  intro k l
  dsimp only
  rw [h.display a _ (.inl (by omega))]
  exact (done r).2 k l

theorem Seed.infinite (h : Seed x b p q c) (a : admissible u v=true)
    (r : active p q c u v=true) (k : Nat) :
    read (path x (b-41) u v) b k≠[] := by
  rw [h.display a _ (.inr r)]
  exact endless r k

theorem machine (h : Seed x (post m) p q c) (a : 0<m) :
    (∀k, Covers p q c false false k →
      read (run x) (post m) k=(current p q c k).tape) ∧
    ((∃t,Cycle.alarm (run x) t) ↔ ¬halt p q c) ∧
    (¬halt p q c → Cycle.Miss (run x) (1677*m+8)) := by
  refine ⟨fun k z => ?_,acknowledgment h a⟩
  have j := h.display (by decide) k z
  rw [ordinary,genuine] at j
  exact j

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Pending
