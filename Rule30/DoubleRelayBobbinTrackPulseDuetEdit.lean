import Rule30.DoubleRelayBobbinTrackPulseDuetBoard

/-! The replacement is made at the two generated singletons. All
other sites and all preceding steps are kept exactly as they were. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Duet
open Packet
set_option Elab.async false

def set (x : Row) (c d : Bool) : Row :=
  fun i => if i=83 then c else if i=255 then d else x i

def trial (x : Row) (c d : Bool) : Nat → Row :=
  Plan.trial x 74 (set (run x 74) c d)

theorem unchanged (x : Row) (c d : Bool) (i : Int) (u : i≠83) (v : i≠255) :
    trial x c d 74 i=run x 74 i := by
  rw [trial,Plan.trial.atDate,set,if_neg u,if_neg v]

theorem contacts (x : Row) (c d : Bool) :
    trial x c d 74 83=c ∧ trial x c d 74 255=d := by
  rw [trial,Plan.trial.atDate]
  exact ⟨rfl,rfl⟩

theorem follows (x : Row) (c d : Bool) : (Loop.plan false).Follows (trial x c d) := by
  apply Plan.trial.follows (Or.inr ⟨_,Loop.ask false 4,rfl⟩)
  intro i l
  rw [set,if_neg (by omega),if_neg (by omega)]
  rfl

variable {x : Row} {a b : Bool}

theorem intact (h : Prepared a b x) : trial x a b=run x := by
  have z : set (run x 74) a b=run x 74 := by
    funext i
    unfold set
    split
    · next p => rw [p,(heads h).1]
    split
    · next p => rw [p,(heads h).2]
    rfl
  funext t
  rw [trial,z]
  by_cases l : t<74
  · exact Plan.trial.early l
  rw [Plan.trial.after (by omega),←run_add,Nat.add_sub_of_le (by omega)]

def toggle (v n : Nat) (b : Bool) := if v.testBit n=b then v else v ^^^ 2^n

theorem put {n v : Nat} (h : Has x 1 n v) (k : Nat) (e : Bool) :
    Has (fun i => if i=1+k then e else x i) 1 n (toggle v k e) := by
  intro i l
  dsimp only
  by_cases b : i=k
  · subst i
    rw [if_pos rfl,toggle]
    split
    · assumption
    · rename_i f
      rw [Nat.testBit_xor,Nat.testBit_two_pow]
      cases p : v.testBit k <;> cases e <;> simp_all
  rw [if_neg (by omega),toggle]
  split
  · exact h i l
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  simpa [b,Ne.symm b] using h i l

theorem applied {n v : Nat} (h : Has x 1 n v) (c d : Bool) :
    Has (set x c d) 1 n (toggle (toggle v 254 d) 82 c) :=
  put (put h 254 d) 82 c

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Duet
