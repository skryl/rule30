import Rule30.ForwardLoomDuelPlan

/-! A commitment to both distances, followed by a generated live tap.
The row carrying the raw Queue is the same row tested for 0011. -/
namespace Rule30.SparseTag.Duel
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open ForwardLoom.Duel (Layout Outcome)
open Focus.Path (state live elapsed)

def opening (m n : Nat) (b : Bool) := run (start m n b) (plan m n b).ticks
def changed (m n : Nat) (b : Bool) := Copy.flip (opening m n b) (plan m n b).tap
def markTime (m n : Nat) (b : Bool) := (plan m n b).signal

variable (m n : Nat) (b : Bool)

theorem moving (i : Nat) (h : live program (raw m n b) (i+1)) :
    let c := clock m n b
    let z := elapsed program (raw m n b) i
    let s := state program (raw m n b) i
    c.State s z ∧ c.parse (c.row z) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,c.RawMove (shape program) (c.row z) d ↔ d=t) ∧
        z+t=elapsed program (raw m n b) (i+1) ∧ c.State (CTS.next s) (z+t) :=
  Focus.Path.move (loaded m n b) rfl h

theorem transit (i : Nat) (l : i<index m n) :
    let c := clock m n b
    let z := elapsed program (raw m n b) i
    let s := state program (raw m n b) i
    z<(plan m n b).age ∧ c.State s z ∧ c.parse (c.row z) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,c.RawMove (shape program) (c.row z) d ↔ d=t) ∧
        z+t=elapsed program (raw m n b) (i+1) ∧ c.State (CTS.next s) (z+t) := by
  refine ⟨?_,moving m n b i (fun j e => valid m n b j (by omega))⟩
  rw [age]
  exact Focus.Path.earlier (loaded m n b) rfl (valid m n b) l

theorem endpoint :
    let s := plan m n b
    let c := clock m n b
    let a := state program (raw m n b) (index m n)
    c.State a s.age ∧ c.parse (c.row s.age) s.address a.tape=true ∧
      c.tap (s.address+1)+↑s.ticks=s.tap ∧
      opening m n b s.tap=c.row s.age (c.tap (s.address+1)) ∧
      a.tape=payload m n b := by
  dsimp only
  have g := Focus.Path.reaches (valid m n b)
  refine ⟨⟨_,g.1,?_⟩,?_,(plan m n b).position _,?_,?_⟩
  · rw [age]
    exact g.2
  · rw [generated]
    exact ((clock m n b).parsed (arrival m n b) ..).mpr ⟨rfl,rfl⟩
  · rw [opening,installed]
    exact (plan m n b).contact _
  rw [generated];rfl

theorem bit :
    opening m n b (plan m n b).tap=(plan m n b).sense ↔ b=true := by
  rw [opening,installed,(plan m n b).head _ _ (arrival m n b)]
  change some b=some true ↔ _
  simp

theorem result : Outcome (start m n b) (markTime m n b) (m≠n ∨ b=true) := by
  rw [←bit,←test,opening,installed]
  exact (plan m n b).report _ (enough m n b)

theorem report :
    Outcome (start m n b) (markTime m n b) (Reaches (CTS.initial program (raw m n b))) := by
  rw [source]
  exact result m n b

theorem exact : Prefix.alarm.eventually (start m n b) ↔
    Reaches (CTS.initial program (raw m n b)) := by
  rw [Prefix.hears]
  by_cases h : Reaches (CTS.initial program (raw m n b))
  · exact iff_of_true ((report m n b).1 h).rings h
  exact iff_of_false ((report m n b).2 h) h

theorem observer : Prefix.alarm.eventually (start m n b) ↔
    ∃ i,(clock m n b).RawReport (shape program) 3 i 0 :=
  (exact m n b).trans ((clock m n b).rawObserver (p:=target) (loaded m n b) rfl)

end Rule30.SparseTag.Duel
