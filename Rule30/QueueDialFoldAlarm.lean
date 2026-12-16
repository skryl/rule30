import Rule30.QueueDialFoldEncode

/-! An actual first 01 at the stationary entrance, or silence at every
tick. Both the final generated read and true exhaustion precede the
contact, and hence precede the first possible alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
open Compass.Pulse (Word)
open QueueVeto
open Flare.Focus.Path (live)

variable (p : Frontier.Route) (q : Request)

def contact := (p q.w q.b).tick-delta q
def report := Frontier.report p q.w q.b-delta q

theorem contactDate : delta q+contact p q=(p q.w q.b).tick := by
  have h := (p q.w q.b).afterRead
  have := dated q
  rw [contact,Nat.add_sub_of_le (by omega)]

theorem reportDate : delta q+report p q=Frontier.report p q.w q.b := by
  have := contactDate p q
  have := Frontier.spare p q.w q.b
  rw [report,Nat.add_sub_of_le (by omega)]

theorem later : activation q<contact p q ∧ contact p q<report p q := by
  have := dated q
  have := contactDate p q
  have := reportDate p q
  have := (p q.w q.b).afterRead
  have := Frontier.spare p q.w q.b
  omega

theorem afterEmpty (h : result q=false) : strobe q (k q+1)<contact p q := by
  have a : Frontier.time q.w q.b (k q+1)<(p q.w q.b).tick := (p q.w q.b).afterStop h
  rw [←postTime q 1 (before q),←contactDate p q] at a
  omega

theorem delivery :
    run (start p q) (contact p q) (Frontier.origin q.w.length)=result q := by
  rw [start,←run_add,contactDate]
  exact Frontier.value p q.w q.b

theorem firstAlarm (h : result q=false) :
    Watched.Control.First (start p q) (report p q) := by
  obtain ⟨a,z⟩ := Frontier.rings p q.w q.b h
  constructor
  · rw [start,←run_add,reportDate];exact a
  intro i l
  rw [start,←run_add]
  exact z _ (by rw [←reportDate p q];omega)

theorem silent (h : result q=true) (t : Nat) : ¬Watched.alarm.fires (run (start p q) t) := by
  rw [start,←run_add]
  exact Frontier.quiet p q.w q.b h _

def valid (i : Nat) := result q=true ∨ i≤k q+1

theorem lives (i : Nat) (h : valid q i) : live Copper.Pad.program q.v i := by
  intro j l
  rcases h with g|g
  · exact forever q g _
  exact before q j (by omega)

theorem within (i : Nat) (h : valid q i) (a : result q=false) :
    strobe q i<report p q := by
  have g : strobe q i≤strobe q (k q+1) := by
    have u : i≤k q+1 := by unfold valid at h;rw [a] at h;simp at h;exact h
    rcases Nat.eq_or_lt_of_le u with rfl|r
    · exact Nat.le_refl _
    exact Nat.le_of_lt (Binary.earlier (loaded p q) rfl (before q) r)
  exact Nat.lt_trans (Nat.lt_of_le_of_lt g (afterEmpty p q a)) (later p q).2

theorem fixedDate :
    entry q+contact Frontier.fixed q=15*Frontier.power q.w.length := by
  rw [←adjusted,Nat.add_assoc,contactDate]
  exact (Frontier.blind _ _).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
