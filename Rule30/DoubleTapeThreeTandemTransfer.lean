import Rule30.DoubleTapeThreeTandemPair

/-!
Forward transfer from X into Y. The return label is read at the
station, from two sites, and means the number of successful X debits.
With a complemented destination the actual sampled digits represent
an increment by that amount, assuming space. With an ordinary
destination both operations are saturated subtractions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem
open Two.Feedback
open Five.PairLatch (value)
open Section (units)
set_option Elab.async false

namespace Section
variable {u : Section} {x : Row} {q : State}

def sample (u : Section) (x : Row) := Three.read (run x u.time)
def remaining (u : Section) (x : Row) := if u.sample x=2 then u.output x else 0
def complement (u : Section) (a : Nat) := u.modulus-1-a

theorem Trace.report (h : u.Trace x q) : u.sample x=u.next q :=
  h.station.readout

theorem Trace.remaining (h : u.Trace x q) : u.remaining x=u.amount-units q := by
  rw [Section.remaining,h.report]
  have b := h.balance
  split
  · rename_i e
    rw [if_pos e] at b
    omega
  rename_i e
  rw [u.clears] at e
  omega

theorem Trace.credit (h : u.Trace x q) :
    u.complement (u.output x)=(u.complement u.amount+units q)%u.modulus := by
  have z : u.amount<u.modulus := Five.PairLatch.bound _
  have a : u.output x<u.modulus := by
    have t := Five.PairLatch.bound (u.bank.output x u.count)
    rw [h.words.2.2,h.words.2.1,Five.Tandem.length,Five.Tandem.length] at t
    simp only [modulus,output,h.words.2.2,h.words.2.1]
    exact t
  have b := h.balance
  unfold complement
  split at b
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem alternate (u : Section) :
    units (u.next 0)=if u.amount=0 then 1 else 2 := by
  rw [answer,if_neg (fun a => (by decide : (0:State)≠2) a.1)]
  by_cases z : u.amount=0
  · rw [if_pos ⟨by decide,z⟩,if_pos z];rfl
  rw [if_neg (fun a => z a.2),if_neg z];rfl

end Section

namespace Test

theorem transfer (u : Test) :
    let x := u.input 2
    let y := run x u.x.time
    units (u.x.sample x)=min u.x.amount 2 ∧
    u.x.remaining x=u.x.amount-2 ∧
    u.y.remaining y=u.y.amount-units (u.x.sample x) ∧
    u.y.complement (u.y.output y)=
      (u.y.complement u.y.amount+units (u.x.sample x))%u.y.modulus ∧
    ∀ t, Bank.alarm.fires (run x t) ↔
      t=u.date ∧ units (u.x.sample x)≤u.y.amount := by
  obtain ⟨a,b,c⟩ := u.execute 2
  dsimp only
  rw [a.report]
  exact ⟨u.x.request,a.remaining,b.remaining,b.credit,c⟩

theorem conservation (u : Test) (space : min u.x.amount 2≤u.y.amount) :
    let x := u.input 2
    let y := run x u.x.time
    u.y.complement (u.y.output y)=u.y.complement u.y.amount+min u.x.amount 2 ∧
    u.x.remaining x+u.y.complement (u.y.output y)=u.x.amount+u.y.complement u.y.amount ∧
    Bank.alarm.fires (run x u.date) := by
  obtain ⟨a,b,_,d,e⟩ := u.transfer
  rw [a] at d e
  have z : u.y.amount<u.y.modulus := Five.PairLatch.bound _
  rw [Nat.mod_eq_of_lt (by unfold Section.complement;omega)] at d
  refine ⟨d,?_,(e _).mpr ⟨rfl,space⟩⟩
  rw [b,d]
  omega

theorem alternate (u : Test) (t : Nat) :
    Bank.alarm.fires (run (u.input 0) t) ↔
      t=u.date ∧ (if u.x.amount=0 then 1 else 2)≤u.y.amount := by
  rw [(u.execute 0).2.2,u.x.alternate]

theorem distinguish (u : Test) (lt : u.x.amount<2) (e : u.y.amount=u.x.amount) :
    Bank.alarm.fires (run (u.input 2) u.date) ∧
    ∀ t, ¬Bank.alarm.fires (run (u.input 0) t) := by
  refine ⟨(u.exact_time _).mpr ⟨rfl,by omega⟩,?_⟩
  intro t
  rw [u.alternate]
  split <;> omega

end Test
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem
