import Rule30.HiddenIndexSelect

/-!
One fixed alarm reads whichever address is marked, on every tape.
No site of the detector or input protocol depends on the answer.
-/
namespace Rule30.HiddenIndex
open HiddenTile HiddenTile.Relay HiddenSpark
open Ruler (frame)

def arrival (k : Nat) := 919+2652*k

theorem after (f : Data) (k t : Nat) :
    hit (run (ask f k) (2+t)) ↔
      hit (run (input (39*k) (earlier f k) (f k) true) t) := by
  rw [run_add,select,load,alarm]

theorem never (f : Data) (k : Nat) (h : f k=false) (t : Nat) :
    ¬hit (run (ask f k) t) := by
  by_cases r : t<2
  · exact startQuiet f k t r
  rw [show t=2+(t-2) by omega,after,h]
  exact silent _ _ rfl _

theorem firstHit (f : Data) (k : Nat) (h : f k=true) :
    hit (run (ask f k) (arrival k)) ∧ ∀ t<arrival k, ¬hit (run (ask f k) t) := by
  obtain ⟨u,v⟩ := first (39*k) (earlier f k)
  constructor
  · rw [show arrival k=2+(917+68*(39*k)) by unfold arrival;omega,after,h]
    exact u
  intro t l
  by_cases r : t<2
  · exact startQuiet f k t r
  rw [show t=2+(t-2) by omega,after,h]
  exact v _ (by unfold arrival at *;omega)

theorem index (f : Data) (k : Nat) :
    detector.eventually (ask f k) ↔ f k=true := by
  simp only [Detector.eventually,measured]
  constructor
  · rintro ⟨t,e⟩
    cases h : f k
    · exact False.elim (never f k h t e)
    rfl
  exact fun h => ⟨_,(firstHit f k h).1⟩

theorem compare (f g : Data) :
    (∀ k, detector.eventually (ask f k) ↔ detector.eventually (ask g k)) ↔ f=g := by
  simp only [index]
  exact ⟨fun h => funext fun i => Bool.eq_iff_iff.mpr (h i),fun h => by rw [h];simp⟩

theorem capacity (f g : Data) (e : tape f=tape g) : f=g :=
  (compare f g).mp fun k => by rw [ask,ask,e]

theorem stored (f g : Data) (t : Nat) (e : run (tape f) t=run (tape g) t) :
    f=g := by
  apply capacity
  funext i
  have h := congrFun (congrArg (fun x => run x (16*t)) e) (i+17*↑t)
  dsimp only at h
  rw [←run_add,←run_add,idleTape,idleTape,
    show i+17*↑t+2-↑(t+16*t:Nat)=i+2 by omega,braid,braid,lane,lane,clock,clock,
    show (15+(t+16*t))%17=15 by omega] at h
  exact h

end Rule30.HiddenIndex
