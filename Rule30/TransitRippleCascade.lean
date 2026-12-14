import Rule30.TransitRippleWords

/-!
At every depth the lower and higher interpretations are the same
physical configuration. A pass offers the just-written target as
the next command of the higher copy on this very scan. A hold waits
one local period and offers the retained input at that time.
-/
namespace Rule30.Transit.Ripple
open Ruler (frame)

def start (q : Low) : State := ⟨q.root,0⟩
def carry (b c : Bool) := b && (c ^^ b)

variable (q : Low) (i : Nat) (b c : Bool) (u : Nat)

/-- No new preparation is needed at greater depths. -/
theorem load.appears :
    (start q).iter (8*(2^i*rank b c u-1))=load q i b c u := by
  rw [State.cycle,start,load]
  simp

theorem rank.next :
    rank (!b) (c ^^ b) (u+(carry b c).toNat)=rank b c u+1 := by
  cases b <;> cases c <;> simp [rank,carry] <;> omega

/-- Exact recurring transition of all three fields. It gives
the whole infinite row again, without erasing anything below. -/
theorem load.next :
    (load q i b c u).iter (period i)=load q i (!b) (c ^^ b) (u+(carry b c).toNat) := by
  rw [period,State.cycle]
  have h := load.exact q i b c u
  have g := load.exact q i (!b) (c ^^ b) (u+(carry b c).toNat)
  rw [rank.next,Nat.mul_succ] at g
  have eq : (load q i b c u).y+2^i=(load q i (!b) (c ^^ b) (u+(carry b c).toNat)).y :=
    by omega
  rw [eq]
  rfl

theorem load.returns :
    frame (load q i b c u).encode (128*period i)=
      (load q i (!b) (c ^^ b) (u+(carry b c).toNat)).encode := by
  rw [State.forever,load.next]

theorem rank.double :
    rank true c u=2*rank (!c) (!Level.odd u) (u/2) := by
  by_cases h : u%2=1
  · cases c <;> simp [rank,Level.odd,h] <;> omega
  cases c <;> simp [rank,Level.odd,h] <;> omega

/-- On a pass, read the freshly written second bit as the
command at the very next level. The rest of U is split exactly. -/
theorem load.pass :
    load q i true c u=load q (i+1) (c ^^ true) (!Level.odd u) (u/2) := by
  rw [load,load,rank.double,Nat.pow_succ,Nat.mul_assoc]
  simp

/-- On a hold, that level is entered with the same data on
the following visit instead. -/
theorem load.hold :
    (load q i false c u).iter (period i)=load q (i+1) (!c) (!Level.odd u) (u/2) := by
  rw [load.next]
  simp only [carry,Bool.false_and,Bool.toNat_false,Nat.add_zero,Bool.not_false,Bool.xor_false]
  rw [load.pass];simp

/-- Both logical descriptions identify the very same write,
at ray distance(i+1), on this single launch. -/
theorem load.handoff :
    let s := load q i true c u
    visit s.encode (i+1)=true ∧
    written s.encode (i+1)=raw (frame s.encode (128*period i)) i ∧
    written s.encode (i+1)= !c := by
  obtain ⟨v,x,_⟩ := load.data q (i+1) (c ^^ true) (!Level.odd u) (u/2)
  rw [← load.pass] at v x
  have h := (load.compute q i true c u).2.1
  dsimp only
  rw [v,x,h]
  simp

end Rule30.Transit.Ripple
