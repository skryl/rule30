import Rule30.DoubleTapeThreeTandemFinite
import Rule30.DoubleTapeThreeReportTail

/-!
An arbitrary positive number of tandem limbs at any cut of a finite
script. The station may start or resume this section in any trit.
Only the designated final boundary can report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem
open Two.Feedback
open Five.PairLatch (value)
open Report.End (Tail)
set_option Elab.async false

def Clear (x : Row) (t : Nat) := ∀ j<t, ¬Bank.alarm.fires (run x j)
def Ready (p : Cycle.Stream) (n i : Nat) (x : Row) (q : State) :=
  Tail 6 p (Bank.mark n) n i x q

variable {n i k j t a : Nat} {x : Row} {p : Cycle.Stream} {q : State}

theorem Clear.append (h : Clear x t) (v : Clear (run x t) a) : Clear x (t+a) := by
  intro j lt
  by_cases early : j<t
  · exact h j early
  have e := v (j-t) (by omega)
  rwa [←run_add,show t+(j-t)=j by omega] at e

theorem Clear.end_at (h : Clear x t)
    (v : ∀ j, Bank.alarm.fires (run (run x t) j) ↔ j=0 ∧ q=0) (j : Nat) :
    Bank.alarm.fires (run x j) ↔ j=t ∧ q=0 := by
  by_cases early : j<t
  · exact iff_of_false (h j early) (fun e => by omega)
  have e := v (j-t)
  rwa [←run_add,show t+(j-t)=j by omega,show (j-t=0)=(j=t) by apply propext;omega] at e

theorem Ready.step (h : Ready p n i x q) (lt : i<n) (b : Report.fits 6 p) :
    (p i).Trace (run x 8888) q ∧
    Ready p n (i+1) (run x (Report.period 6 p i)) ((p i).next q) ∧
    Clear x (Report.period 6 p i) := by
  obtain ⟨v,r⟩ := Report.End.Tail.step h lt
  refine ⟨v,r,?_⟩
  intro t le hit
  have e := ((Report.End.Tail.exact h lt b le).mp hit).2.1
  simp [Bank.mark,show i≠n by omega] at e

theorem Ready.done (h : Ready p n n x q) (t : Nat) :
    Bank.alarm.fires (run x t) ↔ t=0 ∧ q=0 :=
  Report.End.Tail.terminal h (by simp [Bank.mark]) t

structure Section where
  bank : Bank
  more : Nat

namespace Section

def count (u : Section) := u.more+1
def time (u : Section) := 14646*u.count
def bits (u : Section) := u.bank.lower u.count
def amount (u : Section) := value u.bits
def modulus (u : Section) := 2^u.bits.length
def output (u : Section) (x : Row) := value (u.bank.output x u.count)
def middle (u : Section) (x : Row) := value (u.bank.middle x u.count)
def next (u : Section) (q : State) := u.bank.state q u.count
def matchesAt (u : Section) (p : Cycle.Stream) (i : Nat) :=
  ∀ j, j<u.count → p (i+j)=u.bank.script j

def units (q : State) := (Bank.initialB q).toNat+(Bank.initialC q).toNat

theorem answer (u : Section) (q : State) :
    u.next q=if q=2 ∧ u.amount=0 then 1
      else if q≠1 ∧ u.amount=(Bank.initialB q).toNat then 0 else 2 := by
  rw [next,count,u.bank.control,(u.bank.flags q _).1,(u.bank.flags q _).2]
  simp [Bank.residual,Bank.initialB,Bank.initialC,amount,bits,count]

theorem clears (u : Section) (q : State) : u.next q=2 ↔ units q≤u.amount := by
  rw [answer]
  have h : q=0 ∨ q=1 ∨ q=2 := by decide +revert +kernel
  rcases h with rfl|rfl|rfl <;>
    simp [units,Bank.initialB,Bank.initialC]
  · omega
  split
  · simp_all
  split <;> simp <;> omega

theorem request (u : Section) : units (u.next 2)=min u.amount 2 := by
  rw [answer]
  by_cases z : u.amount=0
  · rw [if_pos ⟨rfl,z⟩,z];rfl
  rw [if_neg (fun a => z a.2)]
  by_cases e : u.amount=1
  · rw [if_pos ⟨by decide,e⟩,e];rfl
  rw [if_neg (fun a => e a.2),Nat.min_eq_right (by omega)]
  rfl

variable {u : Section}

theorem matchesAt.block (a : u.matchesAt p i) (h : Ready p n (i+j) x q)
    (lt : i+u.count≤n) (hj : j<u.count) (f : Report.fits 6 p) :
    (u.bank.block j).Trace (run x 8888) q ∧
    Ready p n (i+j+1) (run x 14646) ((u.bank.script j).next q) ∧ Clear x 14646 := by
  have b := h.step (by omega) f
  rw [Report.period,a j hj,u.bank.cost,show Report.wait 6+5758=14646 by rfl] at b
  have l := Report.End.Tail.payload h (by omega)
  rw [a j hj] at l
  exact ⟨(Tandem.send l.1 l.2).1,b.2⟩

theorem matchesAt.walk (a : u.matchesAt p i) (h : Ready p n i x q)
    (lt : i+u.count≤n) (f : Report.fits 6 p) (le : j≤u.count) :
    Ready p n (i+j) (run x (14646*j)) (u.bank.state q j) ∧ Clear x (14646*j) := by
  induction j with
  | zero => exact ⟨h,fun _ lt => by omega⟩
  | succ j ih =>
    obtain ⟨s,b⟩ := ih (by omega)
    obtain ⟨_,v,z⟩ := a.block s lt (by omega) f
    rw [Nat.mul_succ,run_add]
    exact ⟨v,b.append z⟩

structure Trace (u : Section) (x : Row) (q : State) : Prop where
  limb : ∀ j, j<u.count → (u.bank.block j).Trace (Bank.row x j) (u.bank.state q j)
  station : Mode (run x u.time) (u.next q)
  clear : Clear x u.time

theorem matchesAt.send (a : u.matchesAt p i) (h : Ready p n i x q)
    (lt : i+u.count≤n) (f : Report.fits 6 p) :
    u.Trace x q ∧ Ready p n (i+u.count) (run x u.time) (u.next q) := by
  obtain ⟨s,c⟩ := a.walk h lt f (Nat.le_refl _)
  refine ⟨⟨?_,s.2,c⟩,s⟩
  intro j hj
  rw [Bank.row,run_add]
  exact (a.block (a.walk h lt f (Nat.le_of_lt hj)).1 lt hj f).1

theorem Trace.words (h : u.Trace x q) :
    u.bank.operand x u.count=u.bits ∧
    u.bank.middle x u.count=Five.Tandem.subtract u.bits (Bank.initialB q) ∧
    u.bank.output x u.count=Five.Tandem.subtract (u.bank.middle x u.count) (Bank.initialC q) :=
  Bank.sampled u.count h.limb

theorem Trace.balance (h : u.Trace x q) :
    u.output x+units q=u.amount+if u.next q=2 then 0 else u.modulus := by
  obtain ⟨v,z⟩ := Bank.measured u.count h.limb
  rw [h.words.1] at v
  have e := u.bank.distinct q u.more
  have a : ∀ b c, ¬(b=true ∧ c=true) →
      u.modulus*b.toNat+u.modulus*c.toNat=
        if Bank.residual b c=2 then 0 else u.modulus := by
    intro b c d
    cases b <;> cases c <;> simp [Bank.residual] at *
  have r := a _ _ e
  rw [output,units,amount,next,count,u.bank.control,←r]
  unfold modulus bits at *
  unfold count at *
  omega

end Section
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem
