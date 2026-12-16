import Rule30.CopperGuardDuetLayout

/-!
The four-tick outlet feeds an OR receiver. An active guard is
duplicated on the first two arriving rays. The ordinary two-site
panel is loaded without reference to the transition results.
-/
namespace Rule30.Copper.GuardDuet.Board
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open QueueVeto
set_option maxRecDepth 8192
variable (b : Board)

open Frontier.Dual (Loaded)

def pulse : Row := fun i => if i<0 then false else b.signal i
def impact (t : Nat) := frame (b.line) (b.release+t)
def station := b.cut-3-31+↑(b.trigger)
def boundary := b.station-41*↑(b.trigger)

theorem raw (i : Int) (l : b.cut≤i) : b.signal i=b.pulse i := by
  rw [pulse]
  split
  · rename_i e
    rw [below _ _ e,corridor,Copper.upper _ _ _ _ _ l]
  rfl

theorem frontHigh : Frontier.First (b.pulse) (Frontier.lead (b.bad)) := by
  obtain ⟨a,q,c⟩ := b.exposed
  cases d : b.bad
  · rw [d] at a q c
    refine ⟨?_,c⟩
    intro i l
    rcases (show i<0 ∨ i=0 ∨ i=1 by change i<2 at l;omega) with g|rfl|rfl
    · rw [pulse,if_pos g]
    · exact a
    exact q
  rw [d] at a
  exact ⟨fun i g => by rw [pulse,if_pos (show i<0 from g)],a⟩

theorem travel (t : Nat) (i : Int) (l : b.cut≤i) :
    b.impact t i=frame (b.pulse) t i := by
  rw [impact,Ruler.add]
  exact Ruler.same (b.raw) _ _ l

theorem blank (t : Nat) (i : Int) (l : b.cut≤i) (h : i< -2*↑t) :
    b.impact t i=false := by
  rw [b.travel _ _ l]
  exact (Frontier.advance (b.frontHigh) t).1.1 _ (by unfold Frontier.lead;split <;> omega)

theorem levels (t : Nat) (p : 0<t) (u : t≤b.flight)
    (i : Int) (l : -2*↑t≤i) (h : i≤ -2*↑t+1) : b.impact t i=b.bad := by
  rw [b.travel _ _ (by unfold cut;omega)]
  have q := Frontier.advance (b.frontHigh) t
  cases v : b.bad <;> rw [v] at q
  · exact q.1.1 _ (by change i<2-2*↑t;omega)
  rcases (show i=Frontier.lead true-2*↑t ∨ i=Frontier.lead true-2*↑t+1 by unfold Frontier.lead;simp;omega) with e|e
  · exact (congrArg _ e).trans q.1.2
  exact (congrArg _ e).trans (q.2 p)

theorem received : Loaded (frame (b.line) (b.land)) (b.cut) := by
  constructor
  intro i l
  rw [land,Ruler.add]
  have e : frame (b.corridor) (b.flight) i=
      Frontier.Dual.strip (b.cut-3) i := Copper.lower _ _ _ _ _ l
  rw [←e,frame,frame]
  exact light_cone (fun j _ h => b.below _ (by unfold cut at l;omega))

theorem response :
    Coupler.Panel (run (b.line) (b.trigger)) (b.station) ∧
    run (b.line) (b.trigger) (b.station+31)=b.bad := by
  have p := (b.received).panel
  have e := (b.received).output
  rw [←Ruler.add,←trigger] at p e
  change frame _ _ _=(b.impact (b.flight) (b.cut) || b.impact (b.flight) (b.cut+1)) at e
  rw [b.levels _ (b.gap).1 (Nat.le_refl _) _ (by unfold cut;omega) (by unfold cut;omega),
      b.levels _ (b.gap).1 (Nat.le_refl _) _ (by unfold cut;omega) (by unfold cut;omega),
      Bool.or_self] at e
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [station,show b.cut-3-31+↑(b.trigger)-↑i=
      b.cut-3-31-↑i+↑(b.trigger) by omega]
    exact p.1 _
  · intro i l
    rw [station,show b.cut-3-31+↑(b.trigger)+1+↑i=
      b.cut-3-31+1+↑i+↑(b.trigger) by omega]
    exact p.2 _ l
  rw [station,show b.cut-3-31+↑(b.trigger)+31=
    b.cut-3+↑(b.trigger) by omega]
  exact e

end Rule30.Copper.GuardDuet.Board
