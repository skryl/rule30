import Rule30.BobbinPinCells

/-! A direct physical gate on a newborn clock tap. The growing queue still uses a timed reader. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

theorem machine (a b : Bool) :
    let z := encoding.row [a,b]
    let s := CTS.initial source (input a b)
    simulation.Rel s z ∧
    (Watched.alarm.eventually z ↔ Halts CTS.next CTS.halted s) ∧
    (Watched.alarm.eventually z ↔ (a && b)=false) ∧
    ((a && b)=false → (∀ j,line source (input a b) j=[] ↔ stop a b≤j) ∧
      parse a b (stop a b) (now a b (stop a b)) (stop a b) [] ∧
      time a b (stop a b)<due ∧ Watched.Control.First z due) ∧
    ((a && b)=true → (∀ t,¬Watched.alarm.fires (run z t)) ∧ Pops.Growing (input a b)) := by
  dsimp only
  refine ⟨begins a b,?_⟩
  rw [installed]
  have e : Watched.alarm.eventually (row a b) ↔ (a && b)=false := by
    constructor
    · rintro ⟨t,h⟩
      cases q : a && b
      · rfl
      exact False.elim ((ordinary a b).2 q t h)
    exact fun h => ⟨due,((ordinary a b).1 h).1⟩
  refine ⟨e.trans (exact a b).symm,e,?_,?_⟩
  · intro h
    obtain ⟨l,f⟩ := ending h
    exact ⟨exhaustion h, (unique a b l _ _).mpr
      ⟨rfl,((exhaustion h _).mpr (Nat.le_refl _)).symm⟩,f,(ordinary a b).1 h⟩
  intro h
  refine ⟨(ordinary a b).2 h,?_⟩
  cases a <;> cases b <;> first | contradiction | exact grows

theorem newborn (b : Bool) :
    let z := encoding.row [true,b]
    let t := returnDate b
    let d := point gate pin
    let r := point t pin
    time true b 1=gate ∧ time true b 3=t ∧ gate<t ∧ t<due ∧
      line source (input true b) 1=[b,false]++P ∧
      (line source (input true b) 3).head?=some true ∧
      (clock true b).tap (1+1+2)=pin ∧ (clock true b).tap (3+1)=pin ∧
      run z gate d=b ∧ run z t r=(!b) ∧
      trial true b gate d=(!b) ∧ trial true b t r=b ∧
      Reports (run z) b ∧ Reports (trial true b) (!b) := by
  dsimp only
  rw [installed]
  have u := returns b
  have g := testAt true b
  have f : view (trial true b gate) gate pin=(!b) := by
    rw [g,(reversed _ _).2];rfl
  rw [moving,moving,(timing b).1,(timing b).2.1] at u
  obtain ⟨p,q,h,s⟩ := timing b
  exact ⟨p,q,h,s,(firstBirth b).1,by rw [(firstBirth b).2];rfl,
    tapped _ _,tapped _ _,u.1,u.2,f,(afterEdit b).2.1,ordinary true b,veto true b⟩

theorem decisive :
    (∀ t,¬Fires (run (row true true)) t) ∧
    (Fires (trial true true) due ∧ ∀ j,j<due → ¬Fires (trial true true) j) ∧
    (∀ i v,¬parse true true 3 (trial true true (time true true 3)) i (true::v)) ∧
    (∀ n,¬Watched.alarm.fires (QueueVeto.Frontier.Trace.edit (row true true)
      (returnDate true) (point (returnDate true) pin) n)) ∧
    (∀ m T,∃ i,14≤i ∧ T<time true true i ∧ ∃ f : Fin m → Nat,
      (∀ j k,j≠k → site i (f j)≠site i (f k)) ∧ ∀ j,Stored i (f j)) := by
  refine ⟨(ordinary true true).2 rfl,(veto true true).1 rfl,?_,readTooLate,windows⟩
  intro i v
  rw [parse,(timing true).2.1]
  exact (afterEdit true).2.2 i v

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
