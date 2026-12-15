import Rule30.DoubleTapeThreeTandemSection

/-!
X first undergoes two debits. Its actual return trit chooses zero,
one or two Y debits, exactly the number of successful X debits.
A final rotation reports whether every requested Y debit succeeded.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem
open Two.Feedback
open Five.PairLatch (value)
open Section (units)
set_option Elab.async false

structure Test where
  x : Section
  y : Section

namespace Test

def split (u : Test) := u.x.count+u.y.count
def count (u : Test) := u.split+1
def date (u : Test) := u.x.time+(u.y.time+9292)
def script (u : Test) : Cycle.Stream := fun i =>
  if i<u.x.count then u.x.bank.script i
  else if i<u.split then u.y.bank.script (i-u.x.count)
  else .key 0

def input (u : Test) (q : State) := Report.End.row 6 u.script (Bank.mark u.count) q u.count

def encoder (f : List Bool → Test) (q : List Bool → State) :=
  Report.End.encoder (fun w => Report.wrap 6 (f w).script (Bank.mark (f w).count)) q
    (fun w => Report.End.length 6 (f w).count)

theorem physical (f : List Bool → Test) (q : List Bool → State) (w : List Bool) :
    (encoder f q).row w=(f w).input (q w) := Report.End.physical _ _ _ _

theorem fits (u : Test) : Report.fits 6 u.script := by
  intro i
  rw [script]
  split
  · exact u.x.bank.fits _
  split
  · exact u.y.bank.fits _
  decide

theorem first (u : Test) : u.x.matchesAt u.script 0 := by
  intro j hj
  rw [script,Nat.zero_add,if_pos hj]

theorem second (u : Test) : u.y.matchesAt u.script u.x.count := by
  intro j hj
  rw [script,if_neg (by omega),if_pos (by unfold split;omega),Nat.add_sub_cancel_left]

theorem final (u : Test) : u.script u.split=.key 0 := by
  rw [script,if_neg (by unfold split;omega),if_neg (by omega)]

theorem start (u : Test) (q : State) : Ready u.script u.count 0 (u.input q) q :=
  Report.End.start _ _ _ _ _

theorem terminal_date (u : Test) : Report.End.date 6 u.script u.count=u.date+8080 := by
  have a (i : Nat) (le : i≤u.split) : Report.clock 6 u.script i=14646*i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have b : (u.script i).period=5758 := by
        rw [script]
        split
        · rw [Bank.cost]
        rw [if_pos (by omega),Bank.cost]
      rw [Report.clock,ih (by omega),Report.period,b,show Report.wait 6=8888 by rfl]
      omega
  rw [Report.End.date,count,Report.clock,a _ (Nat.le_refl _),Report.period,final,Op.period]
  unfold Report.wait date Section.time split
  omega

theorem pin (u : Test) (j : Int) : u.input 0 j≠u.input 2 j ↔ j= -2 := by
  simp only [input,Report.End.row,Report.End.mount,Three.select]
  by_cases e : j= -2
  · subst j
    simp
  by_cases lo : j< -2
  · simp [lo,e]
  rw [if_neg lo,if_neg lo,if_neg e,if_neg e]
  have a : decide ((0:State)≠1)=decide ((2:State)≠1) := rfl
  have b : decide ((0:State)=1)=decide ((2:State)=1) := rfl
  rw [a,b]
  simp [e]

variable {x : Row} {q : State} {u : Test}

theorem last (a : Ready u.script u.count u.split x q) (t : Nat) :
    Bank.alarm.fires (run x t) ↔ t=9292 ∧ q=2 := by
  obtain ⟨_,b,c⟩ := a.step (by rw [count];omega) u.fits
  rw [Report.period,u.final,Op.period,show Report.wait 6+404=9292 by rfl] at b c
  have e := c.end_at (q:=(Op.key 0).next q) (fun j => b.done j) t
  have z : ∀ s : State, (Op.key 0).next s=0 ↔ s=2 := by decide +kernel
  rw [z] at e
  exact e

theorem lower (a : Ready u.script u.count u.x.count x q) :
    u.y.Trace x q ∧ ∀ t,
      Bank.alarm.fires (run x t) ↔ t=u.y.time+9292 ∧ units q≤u.y.amount := by
  obtain ⟨b,r⟩ := u.second.send a (by unfold count split;omega) u.fits
  refine ⟨b,?_⟩
  intro t
  by_cases early : t<u.y.time
  · exact iff_of_false (b.clear t early) (fun h => by omega)
  have e := u.last r (t-u.y.time)
  rwa [←run_add,show u.y.time+(t-u.y.time)=t by omega,
    show (t-u.y.time=9292)=(t=u.y.time+9292) by apply propext;omega,u.y.clears] at e

theorem execute (u : Test) (q : State) :
    let x := u.input q
    u.x.Trace x q ∧ u.y.Trace (run x u.x.time) (u.x.next q) ∧
    ∀ t, Bank.alarm.fires (run x t) ↔ t=u.date ∧ units (u.x.next q)≤u.y.amount := by
  obtain ⟨b,r⟩ := u.first.send (u.start q) (by unfold count split;omega) u.fits
  rw [Nat.zero_add] at r
  obtain ⟨d,s⟩ := u.lower r
  refine ⟨b,d,?_⟩
  intro t
  by_cases early : t<u.x.time
  · exact iff_of_false (b.clear t early) (fun h => by unfold date at h;omega)
  have e := s (t-u.x.time)
  rwa [←run_add,show u.x.time+(t-u.x.time)=t by omega,
    show (t-u.x.time=u.y.time+9292)=(t=u.date) by apply propext;unfold date;omega] at e

theorem exact_time (u : Test) (t : Nat) :
    Bank.alarm.fires (run (u.input 2) t) ↔
      t=u.date ∧ min u.x.amount 2≤u.y.amount := by
  rw [(u.execute 2).2.2,u.x.request]

theorem arithmetic (u : Test) :
    let x := u.input 2
    let y := run x u.x.time
    u.x.output x+2=u.x.amount+(if u.x.amount<2 then u.x.modulus else 0) ∧
    u.y.output y+min u.x.amount 2=
      u.y.amount+(if u.y.amount<min u.x.amount 2 then u.y.modulus else 0) := by
  obtain ⟨b,d,_⟩ := u.execute 2
  have a := b.balance
  have e := d.balance
  simp only [u.x.clears,show units 2=2 by rfl] at a
  simp only [u.y.clears,u.x.request] at e
  refine ⟨?_,?_⟩
  · by_cases lt : u.x.amount<2
    · rw [if_neg (by omega)] at a;rw [if_pos lt];exact a
    rw [if_pos (by omega)] at a
    rwa [if_neg lt]
  by_cases lt : u.y.amount<min u.x.amount 2
  · rw [if_neg (by omega)] at e
    rwa [if_pos lt]
  rw [if_pos (by omega)] at e
  rwa [if_neg lt]

end Test
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem
