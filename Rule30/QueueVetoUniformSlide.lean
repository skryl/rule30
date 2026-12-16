import Rule30.QueueVetoUniformAge

/-! After the source-dependent startup delay the complete physical
row coincides with the earlier installation, including both tails. -/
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

private theorem unique {x y : Row} {r : Int} {t : Nat}
    (h : ∀ i≥r, x i=y i) (g : ∀ i<r, frame x t i=frame y t i) : x=y := by
  apply Classical.byContradiction
  intro e
  obtain ⟨i,l⟩ := exists_rightmost e (r:=r) (fun i a => h i (by omega))
  have z : i<r := by
    apply Int.lt_of_not_ge
    intro v
    exact l.1 (h i (by omega))
  exact (Ruler.front l t).1 (g i z)

theorem slide (x y : Row) (r : Int) (s t : Nat) :
    frame (Copper.stitch x y r (s+t)) s=Copper.stitch (frame x s) y r t := by
  apply unique (r:=r) (t:=t)
  · exact fun i l => (Ruler.same (Copper.upper x y r (s+t)) s i l).trans
      (Copper.upper _ _ _ _ _ l).symm
  intro i l
  rw [←Ruler.add,Copper.lower _ _ _ _ _ l,Copper.lower _ _ _ _ _ l]

variable (w : Word) (b : Bool)

theorem depart : frame (prepare w b) (slot w b)=stage w b := by
  rw [prepare,(schedule w b).1,slide,stage]
  apply unique (r:=crown w.length) (t:=beginAt w b)
  · intro i l
    rw [Copper.upper _ _ _ _ _ l,Copper.upper _ _ _ _ _ l,moving _ _ _ _ l]
  intro i l
  rw [Copper.lower _ _ _ _ _ l,Copper.lower _ _ _ _ _ l]

theorem clear : frame (line w b) (slot w b)=bare fixed w b := by
  rw [line,Copper.plug,(schedule w b).2.1,slide,depart]
  rfl

theorem matched : run (boot w b) (slot w b)=start fixed w b := by
  funext i
  have q := congrFun (clear w b) (site fixed w b+i)
  rw [frame] at q
  rw [boot,Copper.translate,(schedule w b).2.2.2,Int.add_right_comm,q]
  rfl

theorem observe (t : Nat) :
    run (boot w b) (slot w b+t)=run (start fixed w b) t := by
  rw [run_add,matched]

theorem contact : run (boot w b) (arrival w.length)=Frontier.contact fixed w b := by
  rw [(schedule w b).2.1,observe]
  rfl

theorem prior (t : Nat) (l : t<arrival w.length) :
    ¬Watched.alarm.fires (run (boot w b) t) := by
  obtain ⟨_,_,_,f⟩ := Copper.clean (plate w b).1 (enough w.length)
  rw [atZero]
  simpa only [boot,shift,hit,Copper.translate,Int.add_zero,Int.zero_add] using f t l

end Rule30.QueueVeto.Frontier.Uniform
