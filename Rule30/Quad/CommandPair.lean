import Rule30.Quad.CommandRecallAlarm

/-!
A reusable two-instruction reader. Implication with a true flag
copies the current data at site 7. Set resets the flag. Only the
evolving right word remains variable at the next cycle.
-/
namespace Rule30.Quad.Command.Pair
open Compact (Suffix)
open Fresh (assign)
open Recall (quietRead)
open Remote (fill)

def detector := watch .erase false

structure Slot (P : Program) : Prop where
  first : P.op=.imply
  second : P.rotate.op=.set

def written (x : Row) (d : Bool) := assign (run x 8) 1 d
def stage (x : Row) (d : Bool) := run (written x d) 536
def record (a : Nat) (d : Bool) :=
  fast .set (returned (fill (sampleWord .imply a) 0 d))
def observing (x : Row) (d : Bool) (t : Nat) :=
  if t<8 then run x t else run (written x d) (t-8)

variable {x y : Row} {P : Program} {a : Nat} {p q : Bool} {j : Int}

theorem gate (z : Slot P) (h : Input x P.wire true) :
    run x 8 1=x 7 ∧ Read (run x 8) P.rotate.wire := by
  rw [P.begin,z.first] at h
  exact ⟨h.run8.2,h.run8.1⟩

theorem saved (z : Slot P) (h : Input x P.wire true) (s : Suffix x 1 a) (d : Bool) :
    run (written x d) 272 1=true ∧ Input (stage x d) P.rotate.rotate.wire true ∧
    Suffix (stage x d) 1 (record a d) := by
  have u := (gate z h).2
  have b : Read (written x d) P.rotate.wire := u.replace d
  rw [P.begin,z.first] at h
  have w := b.word (Remote.suffix (h.packed s) 0 d)
  have k : Input (run (written x d) 264) P.rotate.wire d := u.sent d
  rw [P.rotate.begin,z.second] at k
  have t := k.run8.2
  have m := k.round
  have g := k.fast w
  rw [←run_add] at t m g
  exact ⟨t,m,g⟩

theorem unchanged (z : Slot P) (h : Input x P.wire true) : written x (x 7)=run x 8 := by
  funext i
  rw [written,assign]
  split
  · subst i;exact (gate z h).1.symm
  rfl

theorem unedited (z : Slot P) (h : Input x P.wire true) : stage x (x 7)=run x 544 := by
  rw [stage,unchanged z h,←run_add]

theorem observed (z : Slot P) (h : Input x P.wire true) (t : Nat) :
    observing x (x 7) t=run x t := by
  rw [observing,unchanged z h,←run_add]
  split
  · rfl
  rw [show 8+(t-8)=t by omega]

theorem silent (z : Slot P) (h : Input x P.wire true) (d : Bool)
    (t : Nat) (ht : t<544) : ¬ detector.fires (observing x d t) := by
  rw [observing]
  split
  · rename_i e
    intro a
    obtain ⟨n,v,_,g⟩ := (timed h t _ _).mp a
    rw [show n=0 by omega,starts h] at g
    contradiction
  have m : Read (written x d) P.rotate.wire := (gate z h).2.replace _
  have a : Input (run (written x d) 264) P.rotate.wire d := (gate z h).2.sent _
  intro y
  by_cases lo : t-8<264
  · have r := guarantees y
    rw [←run_add] at r
    by_cases e : t-8+8<264
    · exact quietRead m (t-8+8) (by omega) e r
    rw [show t-8+8=264+(t-264) by omega,run_add] at r
    obtain ⟨n,u⟩ := (phase_iff a _).mp r
    omega
  rw [show t-8=264+(t-272) by omega,run_add] at y
  obtain ⟨n,e,q,_⟩ := (timed a _ _ _).mp y
  rw [show n=0 by omega,current,z.second] at q
  exact (by decide : Op.set≠Op.erase) q

theorem direct (x : Row) (n : p≠q) : Rightmost (stage x p) (stage x q) 537 := by
  have d : Rightmost (written x p) (written x q) 1 := by
    constructor
    · simpa [written,assign] using n
    intro i hi
    simp [written,assign,show i≠1 by omega]
  exact d.after 536

theorem travels (e : Rightmost x y j) (lo : 1≤j) (p q : Bool) :
    Rightmost (stage x p) (stage y q) (j+544) := by
  have b := e.after 8
  have w : Rightmost (written x p) (written y q) (j+8) := by
    constructor
    · rw [written,written,assign,assign,if_neg (by omega),if_neg (by omega)]
      exact b.1
    intro i hi
    rw [written,written,assign,assign,if_neg (by omega),if_neg (by omega)]
    exact b.2 _ hi
  rw [show j+544=j+8+↑(536:Nat) by omega]
  exact w.after 536

def bank (x : Row) (p q : Bool) := stage (stage x p) q
def memory (a : Nat) (p q : Bool) := record (record a p) q

theorem first (x : Row) (n : p≠q) (b c : Bool) :
    Rightmost (bank x p b) (bank x q c) 1081 :=
  travels (direct x n) (by decide) b c

theorem second (x : Row) (a : Bool) (n : p≠q) :
    Rightmost (bank x a p) (bank x a q) 537 := direct _ n

end Rule30.Quad.Command.Pair
