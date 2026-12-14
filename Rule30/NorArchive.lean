import Rule30.NorChain
import Rule30.BlockReturn

/-!
The two answers of every instruction occupy distinct right-moving
addresses. A three-cell OR gate reads each answer together with a
second bit. The second gate reads both stored answers, with the
first inverted. Every such gate returns indefinitely, including
under a continuing sequence of independent changes.
-/
namespace Rule30.NorPacket
set_option maxRecDepth 18000
open Pulse BlockReturn Writeback

def relative (r : Row) (t : Nat) : Row := fun i => r (i+t)

theorem shifted (r : Row) (t u : Nat) :
    relative (run r u) (t+u) = cell (relative r t) u := by
  induction u with
  | zero => funext i;simp [run]
  | succ u ih =>
    funext i
    rw [tick,← ih,relative,run,step,localRule]
    simp only [relative]
    congr 2 <;> first | omega | (congr 1 <;> omega)

theorem glue {x y z : Row} {p : Int} {t u : Nat}
    (a : Above p y (cell x t)) (b : Above p z (cell y u)) :
    Above p z (cell x (t+u)) := by
  rw [step_rows]
  exact fun i hi => (b _ hi).trans (a.after u _ hi)

/-- Lower selects the second of the two answer sites. -/
def address (lower : Bool) (k : Nat) :=
  (if lower then leftCmd k else rightCmd k) - 1

theorem addr_mono {m n : Nat} (lower : Bool) (h : m ≤ n) :
    address lower n ≤ address lower m := by
  unfold address leftCmd rightCmd
  split <;> omega

namespace Circuit
variable (m : Circuit)

def upper (k : Nat) := relative (m.firstRow k) (clock k+10)
def lower (k : Nat) := relative (m.secondRow k) (clock k+37)
def snap (second : Bool) (k : Nat) := if second then m.lower k else m.upper k

private theorem to_lower (k : Nat) {p : Int} (h : address true k < p) :
    Above p (m.lower k) (cell (m.upper k) 27) := by
  rw [lower,upper,← shifted]
  intro i hi
  rw [relative,secondRow,at37,Forward.put,if_neg]
  · rfl
  unfold address leftCmd at h
  simp only [if_true] at h
  unfold clock index
  omega

private theorem to_upper (k : Nat) {p : Int} (h : address false (k+1) < p) :
    Above p (m.upper (k+1)) (cell (m.lower k) 285) := by
  rw [upper,lower,← shifted]
  intro i hi
  rw [relative,firstRow,at10,Forward.put,if_neg]
  · rw [entry,secondRow,← run_add,relative,
      show clock (k+1)+10=clock k+37+285 by unfold clock;omega]
  unfold address rightCmd at h
  simp only [Bool.false_eq_true,if_false] at h
  unfold clock index
  omega

theorem next (q : Bool) (k : Nat) :
    Above (address q k-1) (m.snap q (k+1)) (cell (m.snap q k) 312) := by
  cases q with
  | false =>
    exact glue (m.to_lower k (by simp [address,rightCmd,leftCmd];omega))
      (m.to_upper k (by simp [address,rightCmd];omega))
  | true =>
    exact glue (m.to_upper k (by simp [address,rightCmd,leftCmd];omega))
      (m.to_lower (k+1) (by simp [address,leftCmd];omega))

theorem compatible (q : Bool) {k n : Nat} (le : k ≤ n) :
    Above (address q k-1) (m.snap q n) (cell (m.snap q k) (312*(n-k))) := by
  induction n with
  | zero =>
    rw [show k=0 by omega]
    intro i _;simp
  | succ n ih =>
    by_cases eq : k=n+1
    · rw [eq];intro i _;simp
    have bound := addr_mono q (by omega : k ≤ n)
    rw [show 312*(n+1-k)=312*(n-k)+312 by omega]
    exact glue (ih (by omega)) (fun i hi => m.next q n _ (by omega))

theorem blank (q : Bool) (k : Nat) : Blank (m.snap q k) (3:Nat) := by
  have seed : Blank (Forward.seed m.program m.initial) (3:Nat) := by
    intro i hi
    simp [Forward.seed,Packet.Machine.initial,if_neg (by omega : ¬i<0),
      Nat.testBit_and,Plan.Packed.ones_bit,show Forward.reader.size=4 by rfl,
      show ¬i.toNat<4 by omega]
  have first : Blank (m.upper 0) (3:Nat) := by
    intro i hi
    rw [upper,relative,firstRow,at10,Forward.put,if_neg (by unfold clock index;omega),entry]
    exact front seed 10 _ hi
  induction k with
  | zero =>
    cases q with
    | false => exact first
    | true =>
      intro i hi
      exact (m.to_lower 0 (p:=0) (by decide) i (by omega)).trans (front first 27 _ hi)
  | succ k ih =>
    intro i hi
    have neg : address q k < 0 := by
      unfold address leftCmd rightCmd;split <;> omega
    exact (m.next q k i (by omega)).trans (front ih 312 _ hi)

/-- Addresses on the three-cell read window. The output occupies
the marker one tick later, at the same physical site as the answer. -/
structure Receipt (y : Row) (j : Int) (v u : Bool) : Prop where
  zero : y (j-1) = false
  first : y j = v
  second : y (j+1) = u

theorem Receipt.answer {y : Row} {j : Int} {v u : Bool} (g : Receipt y j v u) :
    cell y 1 (j-1) = (v || u) := by
  rw [tick,Pulse.start,Pulse.start,Pulse.start,Int.sub_add_cancel,show j-1+2=j+1 by omega,
    g.zero,g.first,g.second]
  simp

theorem Receipt.agree {x y : Row} {j : Int} {v u : Bool}
    (g : Receipt x j v u) (eq : Above (j-1) y x) : Receipt y j v u :=
  ⟨(eq _ (by omega)).trans g.zero,(eq _ (by omega)).trans g.first,
    (eq _ (by omega)).trans g.second⟩

def saved (q : Bool) (k : Nat) := if q then m.b k else m.a k
def neighbor (q : Bool) (k : Nat) := if q then !m.a k else m.reg k

theorem receipt (q : Bool) (k : Nat) :
    Receipt (m.snap q k) (address q k) (m.saved q k) (m.neighbor q k) := by
  obtain ⟨⟨a,b,c⟩,x,y,z⟩ := checks (m.invariant k) (m.a k) (m.b k)
  cases q with
  | false =>
    have eq : address false k+↑(clock k+10:Nat) = index k-4 := by
      simp [address,rightCmd,clock,index];omega
    change Receipt (m.upper k) _ _ _
    refine ⟨?_,?_,?_⟩ <;> rw [upper,relative]
    · rw [show address false k-1+↑(clock k+10:Nat)=index k-5 by omega];exact a
    · rw [eq];exact b
    rw [show address false k+1+↑(clock k+10:Nat)=index k-3 by omega];exact c
  | true =>
    have eq : address true k+↑(clock k+37:Nat) = index k-18 := by
      simp [address,leftCmd,clock,index];omega
    change Receipt (m.lower k) _ _ _
    refine ⟨?_,?_,?_⟩ <;> rw [lower,relative]
    · rw [show address true k-1+↑(clock k+37:Nat)=index k-19 by omega];exact x
    · rw [eq];exact y
    rw [show address true k+1+↑(clock k+37:Nat)=index k-17 by omega];exact z

end Circuit
end Rule30.NorPacket
