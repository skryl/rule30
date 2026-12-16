import Rule30.QueueVetoWindowCircuit

/-! The decision emerges only after the last selector operates.
Two copies on adjacent rays travel west through the real head
rank to a low-active sender with an OR guard. -/
namespace Rule30.QueueVeto.Window
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
open Parity (total odd bit)
set_option maxRecDepth 8192
open Frontier (lead advance)
open Frontier.Dual (Loaded)

variable (w : Word) (k : Nat)

def pulse : Row := fun i => if i<0 then false else signal w k i
def impact (t : Nat) := frame (line w k) (release w.length k+t)
def station (n k : Nat) := cut n-3-31+↑(trigger n k)
def boundary (n k : Nat) := station n k-41*↑(trigger n k)

theorem raw (i : Int) (l : cut w.length≤i) : signal w k i=pulse w k i := by
  rw [pulse]
  split
  · rename_i e
    rw [below _ _ _ e,corridor,Copper.upper _ _ _ _ _ l]
  rfl

theorem frontHigh : Frontier.First (pulse w k) (lead (parity w)) := by
  obtain ⟨_,a,b,c⟩ := exposed w k
  cases d : parity w
  · rw [d] at a c
    refine ⟨?_,c⟩
    intro i l
    rcases (show i<0 ∨ i=0 ∨ i=1 by change i<2 at l;omega) with g|rfl|rfl
    · rw [pulse,if_pos g]
    · exact a
    exact b
  rw [d] at a
  exact ⟨fun i g => by rw [pulse,if_pos (show i<0 from g)],a⟩

theorem travel (t : Nat) (i : Int) (l : cut w.length≤i) :
    impact w k t i=frame (pulse w k) t i := by
  rw [impact,Ruler.add]
  exact Ruler.same (raw w k) _ _ l

theorem blank (t : Nat) (i : Int) (l : cut w.length≤i) (h : i< -2*↑t) :
    impact w k t i=false := by
  rw [travel w k _ _ l]
  exact (advance (frontHigh w k) t).1.1 _ (by unfold lead;split <;> omega)

theorem levels (t : Nat) (p : 0<t) (u : t≤flight w.length)
    (i : Int) (l : -2*↑t≤i) (h : i≤ -2*↑t+1) : impact w k t i=parity w := by
  rw [travel w k _ _ (by unfold cut;omega)]
  have q := advance (frontHigh w k) t
  cases v : parity w <;> rw [v] at q
  · exact q.1.1 _ (by change i<2-2*↑t;omega)
  rcases (show i=lead true-2*↑t ∨ i=lead true-2*↑t+1 by unfold lead;simp;omega) with e|e
  · exact (congrArg _ e).trans q.1.2
  exact (congrArg _ e).trans (q.2 p)

theorem received : Loaded (frame (line w k) (land w.length k)) (cut w.length) := by
  constructor
  intro i l
  rw [land,Ruler.add]
  have e : frame (corridor w.length) (flight w.length) i=
      Frontier.Dual.strip (cut w.length-3) i := Copper.lower _ _ _ _ _ l
  rw [←e,frame,frame]
  exact light_cone (fun j _ h => below w k _ (by unfold cut at l;omega))

theorem response :
    Coupler.Panel (run (line w k) (trigger w.length k)) (station w.length k) ∧
    run (line w k) (trigger w.length k) (station w.length k+31)=parity w := by
  let n := w.length
  have p := (received w k).panel
  have e := (received w k).output
  rw [←Ruler.add,←trigger] at p e
  change frame _ _ _=(impact w k (flight n) (cut n) || impact w k (flight n) (cut n+1)) at e
  rw [levels w k _ (gap n).1 (Nat.le_refl _) _ (by unfold cut;omega) (by unfold cut;omega),
      levels w k _ (gap n).1 (Nat.le_refl _) _ (by unfold cut;omega) (by unfold cut;omega),
      Bool.or_self] at e
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [station,show cut w.length-3-31+↑(trigger w.length k)-↑i=
      cut w.length-3-31-↑i+↑(trigger w.length k) by omega]
    exact p.1 _
  · intro i l
    rw [station,show cut w.length-3-31+↑(trigger w.length k)+1+↑i=
      cut w.length-3-31+1+↑i+↑(trigger w.length k) by omega]
    exact p.2 _ l
  rw [station,show cut w.length-3-31+↑(trigger w.length k)+31=
    cut w.length-3+↑(trigger w.length k) by omega]
  exact e

end Rule30.QueueVeto.Window
