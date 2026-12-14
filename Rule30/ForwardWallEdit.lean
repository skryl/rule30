import Rule30.ForwardWallTransfer
import Rule30.RingTime

/-!
One-site comparisons. At a ready state a change of hand reverses
every subsequent choice at this record. After a write, changing just
the written site reverses the indicated read on the next sweep.
-/
namespace Rule30.ForwardWall
open RingScan

def flipSite (x : Tape) (j : Nat) : Tape := fun i => if i=j then !(x i) else x i

def target (j : Nat) (s : Bool) := if s then j+7 else j+6

def reverseHand (w : Word) := { w with h := { w.h with a := !w.h.a } }

def State.swapHand (s : State) := { s with hand := !s.hand }

def State.swapLast (s : State) := { s with p := s.p.flip (!s.address) }

theorem one_site (x : Tape) (t j : Nat) (i : Int) :
    row (flipSite (steps x t) j) i=
      if i= -(j:Int) then !(run (row x) t (i+↑t)) else run (row x) t (i+↑t) := by
  rw [←saved,run_eq,row,row]
  by_cases q : i>0
  · rw [if_pos q,if_pos q,if_neg (by omega)]
  rw [if_neg q,if_neg q,flipSite]
  split <;> split <;> first | rfl | omega

theorem earlier (x : Tape) {j k : Nat} (a : k<j) : Through (flipSite x j) x k := by
  intro i h
  rw [flipSite,if_neg (by omega)]

theorem hand_view (x : Tape) (j : Nat) :
    strip (flipSite x (j+5)) j=reverseHand (strip x j) := by
  simp [strip,flipSite,reverseHand]

theorem target_view (x : Tape) (j : Nat) (s : Bool) :
    strip (flipSite x (target j s)) j=
      { strip x j with p := (strip x j).p.flip s } := by
  cases s <;> simp [strip,flipSite,target,Data.flip]

theorem State.different (s : State) (k : Nat) :
    (s.swapHand.advance k).address=(!(s.advance k).address) := by
  induction k with
  | zero => exact s.swap.1
  | succ k ih => rw [advance,advance,address_next,address_next,ih]

theorem State.computed (s : State) :
    let w := (reverseHand (s.word.after 2)).after 6
    w.p.y=(s.next.p.y ^^ s.mode) ∧ w.p.z=(s.next.p.z ^^ !s.mode) := by
  rcases s with ⟨m,h,⟨y,z,u,v⟩⟩
  cases m <;> cases h <;> cases y <;> cases z <;> cases u <;> cases v <;> decide +kernel

theorem State.last_read (s : State) :
    (s.swapLast.word.after 4).p.scratch s.port=(!s.result) := by
  change (s.swapLast.word.after 4).p.scratch s.swapLast.port=_
  rw [(State.physical _).2.1]
  exact s.sensitive.2.2

variable {x : Tape} {r n : Nat} {b : Slot}

theorem Active.command (a : Active x r n b) :
    let s := memory x r n b
    let y := flipSite (steps x (visit r n b)) (b.base+5)
    (strip (steps y 8) b.base).p.y=(!s.next.p.y) ∧
    (strip (steps y 8) b.base).p.z=(!s.next.p.z) ∧
    ∀ k,
      (strip (steps y (elapsed r n k)) b.base).state.address=
      (!(memory x r (n+k) b).address) := by
  let s := memory x r n b
  let y := flipSite (steps x (visit r n b)) (b.base+5)
  have p : Through y (steps x (visit r n b)) (b.base+1) := earlier _ (by omega)
  have w : strip y b.base=s.swapHand.word := by
    unfold y
    rw [hand_view,a.read]
    rfl
  have one : strip (steps y 8) b.base=s.swapHand.next.word := by
    rw [(p.drive a.drive).law (by decide),w]
    exact (State.physical _).2.2
  dsimp only
  rw [one]
  refine ⟨s.swap.2.1,s.swap.2.2,?_⟩
  intro k
  rw [(a.follow p w k).2,State.decode,a.future]
  exact s.different k

/-- The physical complement of the selector at tick two drives one
of the two destinations. Which one depends on the mode. -/
theorem Active.control (a : Active x r n b) :
    let s := memory x r n b
    let y := flipSite (steps x (visit r n b+2)) (b.base+5)
    (strip (steps y 6) b.base).p.y=(s.next.p.y ^^ s.mode) ∧
    (strip (steps y 6) b.base).p.z=(s.next.p.z ^^ !s.mode) := by
  let z := steps x (visit r n b+2)
  have d : Drive z b.base 6 := by
    unfold z
    rw [steps_add]
    exact a.drive.start (by decide)
  have u : Through (flipSite z (b.base+5)) z (b.base+1) := earlier _ (by omega)
  dsimp only
  rw [(u.drive d).law (by decide),hand_view]
  unfold z
  rw [a.window (by decide)]
  exact State.computed _

theorem Active.changed (a : Active x r n b) :
    let s := memory x r n b
    let y := flipSite (steps x (visit r n b+8)) (target b.base s.address)
    strip (steps y (gap r n)) b.base=s.next.swapLast.word ∧
    (strip (steps y (gap r n+4)) b.base).p.scratch s.next.port=(!s.next.result) ∧
    ∀ k, strip (steps y (gap r n+elapsed r (n+1) k)) b.base=
      (s.next.swapLast.advance k).word := by
  let s := memory x r n b
  let y := flipSite (steps x (visit r n b+8)) (target b.base s.address)
  have p : Through y (steps x (visit r n b+8)) (b.base+1) :=
    earlier _ (by unfold target;split <;> omega)
  have e : strip (steps y (gap r n)) b.base=s.next.swapLast.word := by
    rw [a.transport p]
    unfold y
    rw [target_view,a.write,State.swapLast,State.address_next,Bool.not_not]
    rfl
  have l := landing p
  refine ⟨e,?_,?_⟩
  · rw [steps_add,(l.drive a.older.drive).law (by decide),e]
    exact s.next.last_read
  intro k
  rw [steps_add]
  exact (a.older.follow l e k).2

end Rule30.ForwardWall
