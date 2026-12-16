import Rule30.CopperDuoWrites

/-! Contact 31 is the actual head tap. Reversing that contact rejects every
parse with the old head, even when the second contact changes too. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Loop (token pairs snoc sizePairs)
open Pad (program first second)
open Equal (pin roof west)

open Queue.Binary (State parse Move)
variable (n : Nat) (a b : Bool)

def travel (n : Nat) := (scale n).P*epoch n

theorem date : 1+travel n=Loop.span (setup n) := timing n false false

theorem rawAge : (sender n a b).E+epoch n=age (count n) (rest n a b) := by
  have e := (Queue.Binary.reaches (c:=sender n a b) rfl
    (show live program (input n a b) (count n) from
      fun j l => alive n a b j (by omega))).2.1
  change (sender n a b).E+strobe n a b (count n)=
    age (count n) (current n a b (count n)).tape at e
  rw [generated,common _ _ _ _ (Nat.le_refl _)] at e
  exact e

theorem address : (sender n a b).tap (count n+1)+↑(travel n)=31 := by
  have h : (sender n a b).tap (count n+1)=pin (setup n)+1 :=
    tap (setup n) a b (scale n).odd _
  rw [h,Equal.position,←date];omega

private theorem atRow (q : Setup) {p : Nat} (g : p%2=1) (e t : Nat) (i : Int) :
    (clock q a b g e).row t i=run (start q a b) (1+p*t) (i+↑(p*t)) := by
  rw [run_add];rfl

theorem readAt (i : Int) :
    (sender n a b).row (epoch n) i=
      run (start (setup n) a b) (Loop.span (setup n)) (i+↑(travel n)) := by
  rw [sender,atRow,←date,travel]

theorem tapValue :
    let c := sender n a b
    let d := c.tap (count n+1)
    d+↑(travel n)=31 ∧ c.row (epoch n) d=a ∧ c.row (epoch n) (d-2)=(!b) := by
  dsimp only
  have h := address n a b
  refine ⟨h,?_⟩
  rw [readAt,readAt,h,show (sender n a b).tap (count n+1)-2+↑(travel n)=29 by omega]
  exact received _ _ _

theorem erased (v : Bool) (k : Nat) (w : Word) :
    let x := retarget (run (start (setup n) a b) (Loop.span (setup n))) (!a) v
    ¬parse (sender n a b) 3 (fun j => x (j+↑(travel n))) k (a::w)=true := by
  have e := rawAge n a b
  rw [rest] at e
  have h := address n a b
  dsimp only
  apply Queue.Binary.noHead e
  constructor
  · dsimp only
    rw [h,retarget,if_pos rfl,(tapValue n a b).2.1]
    cases a <;> decide
  intro i l
  dsimp only
  rw [readAt,retarget,if_neg (by omega),if_neg (by omega)]

end Rule30.Copper.Duo
