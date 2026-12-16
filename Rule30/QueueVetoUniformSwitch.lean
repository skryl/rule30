import Rule30.QueueVetoUniformSynthesis

/-! Swapping a literal input at the first write exchanges the complete
physical row, including all carry, history and receiver cells. -/
namespace Rule30.QueueVeto.Frontier.Uniform
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Duet (Entry change)

private theorem agree {x z y : Row} {j : Int} {b : Bool}
    (a : Entry x j y b) (h : Entry z j y b) (f : ∀ i≥j, x i=z i) : x=z := by
  funext i
  rcases (show i<j-1 ∨ i=j-1 ∨ j≤i by omega) with l|rfl|l
  · rw [a.1 i l,h.1 i l]
  · rw [a.2.1,h.2.1]
  exact f _ l

private theorem atPin {x z y : Row} {j : Int} {e p : Bool} {u v : Word}
    (a : Entry x j (Duet.prepare j (u++p::v) y) e)
    (h : Entry z j (Duet.prepare j (u++(!p)::v) y) e)
    (l : y (j-7*↑(u++p::v).length-1)=false)
    (q : ∀ i≥j, x i=z i) :
    change (run x (9*u.length+2)) (j-7*↑u.length-7) true=run z (9*u.length+2) := by
  have r : y (j-7*↑(u++(!p)::v).length-1)=false := by
    simpa only [List.length_append,List.length_cons] using l
  have m := Duet.Entry.prefix (u:=u) (v:=p::v) a l
  have n := Duet.Entry.prefix (u:=u) (v:=(!p)::v) h r
  dsimp only [Duet.prepare] at m n
  rw [Duet.prepare.append] at a h
  have f : ∀ i≥j-7*↑u.length, run x (9*u.length) i=run z (9*u.length) i :=
    stages a h (Duet.low _ _ _) (Duet.low _ _ _) q
  have d := Duet.Entry.switch m true
  rw [Bool.xor_true] at d
  have g := agree d n (by
    intro i s
    rw [change.other _ _ _ (by omega),f _ s])
  rw [run_add,run_add,Duet.Entry.transfer m true,g]

theorem chainSwap (u v : Word) (p b : Bool) :
    let n := (u++p::v).length
    let t := 9*u.length+2
    change (run (chain (u++p::v) b) t) (edge n-7*↑u.length-7) true=
      run (chain (u++(!p)::v) b) t := by
  have a := gateInput (u++p::v) b
  have h := gateInput (u++(!p)::v) b
  have d : (u++(!p)::v).length=(u++p::v).length := by simp
  rw [board] at a h
  rw [d] at h
  apply atPin a h (Duet.low _ _ _)
  intro i l
  unfold chain
  simp only [d,if_neg (Int.not_lt.mpr l)]

theorem selectorSwap (w : Word) (b : Bool) :
    change (chain w b) (edge w.length) true=chain w (!b) := by
  funext i
  by_cases g : i=edge w.length
  · rw [g,change.bit]
    simp [chain]
  rw [change.other _ _ _ g]
  simp [chain,g]

end Rule30.QueueVeto.Frontier.Uniform
