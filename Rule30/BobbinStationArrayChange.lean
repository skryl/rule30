import Rule30.BobbinStationArrayLoop

/-!
At one common storage tick the cells belong to distinct rays. A
disturbance whose rightmost change is on ray i reaches the western
edge of the observer at the test for i. It cannot affect any earlier
test and all 278 cells east of that edge remain unchanged there.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Array
open Flight (Blank site span)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def slot (s : List Bool) (i : Nat) : Int := ↑(store s)-↑(read i)-272
def address (m n k : Nat) (s : List Bool) (i : Nat) := site m n k (slot s i)
def instant (m k : Nat) (s : List Bool) := span m k+store s
def check (m n i : Nat) := span m n+read i

def image (m n k : Nat) (s : List Bool) (p q : Bool) :=
  run (input m n s p q) (instant m k s)

def experiment (x y : Row) (u t : Nat) : Row :=
  if t<u then run x t else run y (t-u)

variable (m n k : Nat) (s : List Bool) (p q : Bool) {i : Nat} {y : Row}

theorem bounds (hi : i<s.length) : 1088≤slot s i ∧ slot s i<↑(store s) := by
  have a := times s hi
  unfold slot
  omega

theorem ordered (i j : Nat) :
    address m n k s i-address m n k s j=1360*(↑j-↑i) := by
  unfold address site slot read moment
  omega

theorem fresh (hi : i<s.length) : input m n s p q (address m n k s i)=false := by
  have b := bounds s hi
  exact (installed m n s p q).2 _ (by unfold address site;omega)

theorem before (bound : depth s≤m) (lt : k<n) :
    instant m k s<span m n := by
  have e := Nat.mul_le_mul_right (2^m) (show k+1≤n by omega)
  rw [Nat.succ_mul] at e
  have a : m<2^m := Nat.lt_two_pow_self
  unfold depth at bound
  unfold instant span
  omega

theorem joined (i : Nat) :
    address m n k s i+↑(check m n i)= -272+↑(instant m k s) := by
  unfold address site slot check instant
  omega

theorem testCell (hi : i<s.length) :
    let x := run (input m n s p q) (check m n i)
    x (-272)=(!s[i]) ∧ ∀ j : Int, -271≤j → j≤6 → x j=wanted j := by
  dsimp only [input,check]
  rw [run_add,Flight.arrival (blank _ _ _)]
  have h := atIndex s p q hi
  exact ⟨(data h).1,base (v:=Stream.wire [command s[i],.invert,.nand,.clear] _) h⟩

theorem ordinaryTest (hi : i<s.length) :
    detector.fires (run (input m n s p q) (check m n i)) ↔ s[i]=true := by
  rw [input,check,run_add,Flight.arrival (blank _ _ _)]
  have h := atIndex s p q hi
  rw [cell,Stream.wire,Stream.wire] at h
  rw [test h]
  simp

/-- One rightmost change redirects the alarm for that record even
if arbitrary simultaneous changes have been made farther west. -/
theorem changed (bound : depth s≤m) (lt : k<n) (hi : i<s.length)
    (diff : Rightmost (image m n k s p q) y (address m n k s i)) :
    let x := input m n s p q
    let f := experiment x y (instant m k s)
    (∀ t<check m n i, detector.fires (f t) ↔ detector.fires (run x t)) ∧
    (detector.fires (f (check m n i)) ↔ s[i]=false) := by
  have a := before m n k s bound lt
  have e := joined m n k s i
  have d (t : Nat) (le : instant m k s≤t) :
      Rightmost (run (input m n s p q) t)
        (experiment (input m n s p q) y (instant m k s) t)
        (address m n k s i+↑(t-instant m k s:Nat)) := by
    have h := diff.after (t-instant m k s)
    rw [image,←run_add,Nat.add_sub_of_le le] at h
    rw [experiment,if_neg (by omega)]
    exact h
  constructor
  · intro t ht
    by_cases c : t<instant m k s
    · rw [experiment,if_pos c]
    apply identical
    intro j lo _
    exact ((d t (by omega)).2 _ (by omega)).symm
  have le : instant m k s≤check m n i := by unfold check;omega
  have r := d _ le
  rw [show address m n k s i+↑(check m n i-instant m k s:Nat)= -272 by omega] at r
  obtain ⟨u,v⟩ := testCell m n s p q hi
  have z : experiment (input m n s p q) y (instant m k s) (check m n i) (-272)=s[i] := by
    have ne := r.1
    rw [u] at ne
    cases a' : s[i] <;> rw [a'] at ne <;> simp_all only [Bool.not_false,Bool.not_true,
      ne_eq,Bool.true_eq,Bool.false_eq,Bool.not_eq_true,Bool.not_eq_false]
  rw [fires]
  constructor
  · intro h
    exact z.symm.trans (h _ (by decide) (by decide))
  intro f j lo up
  by_cases l : j= -272
  · rw [l,z,f];rfl
  exact (r.2 _ (by omega)).symm.trans (v _ (by omega) up)

end Rule30.Quad.Command.BobbinStation.Bank.Array
