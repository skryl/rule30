import Rule30.ForwardLoomHarvestQueue

/-! The installer reads each raw bit once and uses the parity of
the remaining length. No value of the live register goes into the
western commands or the reserved-word contact. -/
namespace Rule30.ForwardLoom.Harvest
open Seam Cycle

def orientation (w : Word) := !(odd w.length)
def seed (w : Word) := if orientation w then 1130 else 616
def text : Word → Word
  | [] => terminal
  | b::w => Cycle.frame (odd w.length) b++text w

def rail (w : Word) := Recall.pre (text w) Live.supply
def scan (w : Word) (x : Nat) := lane (text w) x
def input (w : Word) := Harvest.scan (Harvest.full w) (Harvest.seed (Harvest.full w))
def blocks (w : Word) := w.length+4
def date (n i : Nat) := if n<i then 54*n+26 else 54*i+22

theorem parity (c : Bool) (w : Word) : orientation (c::w)=odd w.length := by
  rw [orientation,List.length_cons,stepOdd,Bool.not_not]

theorem terminalSize : terminal.length=108 := by decide +kernel

theorem length (w : Word) : (text w).length=54*(w.length+2) := by
  induction w with
  | nil => exact terminalSize
  | cons b w ih =>
    rw [text,List.length_append,Cycle.size,ih,List.length_cons]
    omega

theorem raw (w : Word) : (text (Harvest.full w)).length=54*(blocks w) := by
  rw [length,Harvest.full,blocks,List.length_cons,List.length_cons]

theorem fixed (w : Word) : Live.Fixed (Harvest.rail w) (w.length+2) := by
  induction w with
  | nil =>
    have g : Live.Fixed Live.supply 0 := fun _ _ => rfl
    have e : (terminal.take 54).length=54 := by rw [List.length_take,terminalSize];decide
    have f : (terminal.drop 54).length=54 := by rw [List.length_drop,terminalSize]
    rw [Harvest.rail,text,←List.take_append_drop 54 terminal,Recall.append]
    exact (g.next _ f).next _ e
  | cons b w ih =>
    rw [Harvest.rail,text,Recall.append,List.length_cons]
    exact ih.next _ (Cycle.size _ _)

theorem initial (w : Word) : low (home (false ^^ orientation w)) (Harvest.seed w) := by
  rw [low,Harvest.seed]
  cases orientation w <;> decide +kernel

theorem expose (b : Bool) (w : Word) (x : Nat) :
    Harvest.scan (b::w) x=
      Recall.line (Cycle.frame (odd w.length) b) (Harvest.rail w) x := by
  rw [Harvest.scan,lane,text,Cycle.combine]
  rfl

theorem offer {q c : Bool} {w : Word} {x : Nat}
    (g : low (home (q ^^ orientation (c::w))) x) :
    Offer (run (Harvest.scan (c::w) x) 22) q c := by
  rw [parity] at g
  rw [Harvest.expose]
  exact (outputFrame g c _).2.2

theorem advance {q c : Bool} {w : Word} {x : Nat}
    (g : low (home (q ^^ orientation (c::w))) x) (e : hit q c=false) :
    ∃y,low (home (turn q c ^^ orientation w)) y ∧
      Route (Harvest.scan (c::w) x) 27 (Harvest.scan w y) := by
  rw [parity] at g
  rw [Harvest.expose]
  exact ⟨_,(stepFrame _ e g).2,Walk.motion (stepFrame _ e) (rhythmFrame _ _)
    (Cycle.size _ _) g _⟩

theorem loaded (w : Word) :
    ∃x,low (home (true ^^ orientation w)) x ∧
      Route (Harvest.input w) 54 (Harvest.scan w x) ∧
      returned (run (Harvest.input w) 76)=loop := by
  have h : low (home (false ^^ orientation (false::true::w))) (Harvest.seed (Harvest.full w)) :=
    initial _
  obtain ⟨y,g,e⟩ := advance h rfl
  change low (home (true ^^ orientation (true::w))) y at g
  obtain ⟨x,m,f⟩ := advance g rfl
  refine ⟨x,m,e.join f,?_⟩
  change returned (run (Harvest.scan (false::true::w) _) _)=_
  rw [show 76=2*27+22 from rfl,run_add,e.eq]
  have a := Harvest.offer g
  have j := a.2.2 rfl
  simp only [east,List.cons.injEq,and_true] at j
  rw [returned,a.1,j.1,j.2.1,j.2.2.1];rfl

end Rule30.ForwardLoom.Harvest
