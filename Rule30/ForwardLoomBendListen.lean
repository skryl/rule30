import Rule30.ForwardLoomBendInstall
import Rule30.HiddenTileIvyFifoLanding

/-! Five fixed samples of the same column. The extra comparison
against two carrier periods excludes reports arbitrarily long
before startup. No synchronization cue is supplied to this test. -/
namespace Rule30.ForwardLoom.Bend.Intake
open HiddenTile
open HiddenTile.Fir (view)
open HiddenTile.Willow (pair Slot)
open HiddenTile.Twig (Feed state)

def listen (r : Nat → Row) (t : Nat) :=
  Ivy.beats r 164 t ∧ r t 0≠r (t+884) 0

def Starts (x : Row) (u : Nat) (f : Feed) (i : Slot) :=
  Ivy.Ready (run x u) f i ∧ ∀ t,t+128289≤u → run x t 0=run x (t+884) 0

variable {x : Row} {u t : Nat} {f : Feed} {i : Slot}

theorem ready (h : Ivy.Ready x f i) (t : Nat) :
    listen (run x) t ↔ ∃k,t=Ivy.period*k+24616 ∧ state f 0 i k=0 := by
  have e := h.beats t
  simp only [Ivy.anchor,Ivy.gate,Nat.add_assoc,show 24452+164=24616 by decide] at e
  refine ⟨fun g => e.mp g.1,fun a => ⟨e.mpr a,?_⟩⟩
  obtain ⟨k,rfl,d⟩ := a
  have s := Ivy.Aligned.signals h
  have b := s k 164 (by decide)
  have c := s k (164+884) (by decide)
  rw [d,Ivy.trace,Ivy.gate,Nat.add_assoc,show 24452+164=24616 by decide] at b
  rw [d,Ivy.trace,Ivy.gate,←Nat.add_assoc,Nat.add_assoc (Ivy.period*k),
    show 24452+164=24616 by decide] at c
  rw [b,c]
  decide +kernel

theorem Starts.before (h : Starts x u f i) (l : t<u) : ¬listen (run x) t := by
  intro a
  by_cases e : t+128289≤u
  · exact a.2 (h.2 t e)
  have g := (Ivy.Aligned.schedule h.1).edges (Ivy.trace (run x u))
  let s := t+152905-u-Ivy.gate
  apply g.quiet (u:=s) 0 (by unfold s Ivy.gate;omega) (by unfold s Ivy.gate;omega)
  have b := a.1.2
  rw [Ivy.edge] at b ⊢
  rw [← run_add,← run_add,
    show u+(Ivy.anchor 0+s)=t+(153069-164) by unfold Ivy.anchor s Ivy.gate;omega,
    show u+(Ivy.anchor 0+s+101)=t+(153069-164)+101 by unfold Ivy.anchor s Ivy.gate;omega]
  exact b

theorem Starts.exactly (h : Starts x u f i) (t : Nat) :
    listen (run x) t ↔ ∃k,t=u+Ivy.period*k+24616 ∧ state f 0 i k=0 := by
  rcases Nat.lt_or_ge t u with l|l
  · exact iff_of_false (h.before l) (fun ⟨_,e,_⟩ => by omega)
  have g := ready h.1 (t-u)
  simp only [listen,Ivy.beats,Ivy.edge,←run_add,←Nat.add_assoc,Nat.add_sub_of_le l] at g
  rw [listen,Ivy.beats,Ivy.edge,Ivy.edge,g]
  apply exists_congr
  intro k
  exact and_congr_left' (by omega)

def line (n : Nat) (q b : Bool) (y : Row) := view (install n q b y) (-16876)
def board (n : Nat) (q b : Bool) (f : Feed) := line n q b (Ivy.supply f 0)

variable (n : Nat) (q b : Bool) (y : Row)

theorem laneAt (l : t+16876≤date n) :
    run (line n q b y) t 0=lane false t (-16876+↑(date n)-↑t) := by
  rw [line,Fir.view_run,view,Int.add_zero,upper _ _ _ _ _ _ (by have := here n;omega)]
  have s : run (input n b) t (-16876)=rest n t (-16876) := by
    cases b
    · exact still n t _
    exact carrier n _ (by have := here n;omega) (by omega)
  rw [s,rest,ground,if_neg (by omega),if_neg (by omega)]

theorem approach : ∀ t,t+128289≤setup n →
    run (line n q b y) t 0=run (line n q b y) (t+884) 0 := by
  intro t l
  unfold setup at l
  rw [laneAt _ _ _ _ (by omega),laneAt _ _ _ _ (by omega),lane,lane,
    HiddenTile.clock,HiddenTile.clock,
    show (t+884)%17=t%17 by omega,
    show ((-16876:Int)+↑(date n)-↑(t+884))%26=(-16876+↑(date n)-↑t)%26 by omega]

theorem start (f : Feed) : Starts (board n q b f) (setup n) f (pair q b) := by
  refine ⟨?_,approach n q b _⟩
  rw [Ivy.Ready,Ivy.machine,board,line,Fir.view_run]
  have e (z : Row) : view (view z (-16876)) 16856=view z (-20) := by
    funext j
    rw [view,view,view,show (-16876:Int)+(16856+j)= -20+j by omega]
  rw [e]
  exact onboard n q b _

theorem reports (f : Feed) (t : Nat) :
    listen (run (board n q b f)) t ↔
      ∃k,t=setup n+Ivy.period*k+24616 ∧ state f 0 (pair q b) k=0 :=
  (start n q b f).exactly t

end Rule30.ForwardLoom.Bend.Intake
