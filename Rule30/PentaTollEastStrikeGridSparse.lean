import Rule30.PentaTollEastStrikeGridSparseFlight
import Rule30.PentaTollEastStrikeGridFifoBell

/-! Eighteen readings at one fixed site give the complete positive
FIFO report. The observation needs neither a queue state nor a clock.
Both sets of nine taps are tested at every possible starting tick. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Sparse
open HiddenTile
open ForwardLoom.B75
open Two.Feedback.Five (Held)
open Fifo (held queue release)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

def probe (x : Row) (t : Nat) := taps x t ∧ taps x (t+113211)

structure Zone (x : Row) (a : Bool) : Prop where
  signal : Region (run x 19) 113192 (a=true)
  guard : ∃p : Prop,Region (run x 113230) 326232 p

variable {x y : Row} {t : Nat} {a : Bool} {events : Nat → Bool}

theorem primary (z : Zone (run x 69537) a) (l : 69537≤t) (u : t<182767)
    (h : taps x t) : t=70515 ∧ a=true := by
  have w := z.signal
  obtain ⟨_,g⟩ := z.guard
  have b := g.cold
  rw [←run_add] at w b
  by_cases e : t<69556
  · exact False.elim (stop w.cold h (by omega) (by omega))
  have v : taps (run x 69556) (t-69556) := by
    rw [←shift,show 69556+(t-69556)=t by omega]
    exact h
  by_cases f : t-69556<113192
  · rcases w.only _ f v with ⟨d,g⟩|d
    · exact ⟨by omega,g⟩
    exact False.elim (stop b h (by omega) (by omega))
  exact False.elim (stop b h (by omega) (by omega))

theorem secondary (z : Zone (run x 69537) a) (l : 182767≤t) (u : t<505633)
    (h : taps x t) : t=183726 := by
  obtain ⟨_,w⟩ := z.guard
  rw [←run_add] at w
  have v : taps (run x 182767) (t-182767) := by
    rw [←shift,show 182767+(t-182767)=t by omega]
    exact h
  rcases w.only _ (by omega) v with ⟨d,_⟩|d <;> omega

theorem window {b : Bool} (z : Zone (run x 69537) a)
    (q : Zone (run (run x 524288) 69537) b) (u : t<524288)
    (p : probe x t) : t=70515 ∧ a=true := by
  obtain ⟨w,d⟩ := p
  by_cases e : t<69537
  · have := (primary z (by omega) (by omega) d).1
    omega
  by_cases v : t<182767
  · exact primary z (by omega) v w
  by_cases s : t<505633
  · have h := secondary z (by omega) s w
    have := secondary z (by omega) (by omega) d
    omega
  have g : taps (run x 524288) (t+113211-524288) := by
    rw [←shift,show 524288+(t+113211-524288)=t+113211 by omega]
    exact d
  have := (primary q (by omega) (by omega) g).1
  omega

def Tracks (x : Row) (events : Nat → Bool) :=
  ∀k, Zone (run x (524288*k+69537)) (events k)

theorem locate (h : Tracks x events) (z : probe x t) :
    ∃k,t=524288*k+70515 ∧ events k=true := by
  let k := t/524288
  have a := h k
  have b := h (k+1)
  rw [run_add] at a
  rw [Nat.mul_succ,run_add,run_add] at b
  have v : probe (run x (524288*k)) (t%524288) := by
    rw [probe,←shift,←shift,←Nat.add_assoc,show 524288*k+t%524288=t by unfold k;omega]
    exact z
  obtain ⟨d,e⟩ := window a b (by omega) v
  exact ⟨k,by unfold k;omega,e⟩

theorem equivalent (h : Tracks x events) (w : Window.Tracks x events) (t : Nat) :
    probe x t ↔ single x t := by
  constructor
  · intro p
    exact (Window.equivalent w t).mpr ((Window.allTicks w t).mpr (locate h p))
  exact fun z => ⟨fewer z.1,fewer z.2⟩

theorem path {i : StrikePort.Digit} (h : Held x (Fifo.path false y) (StrikePort.state i)) :
    Zone x (Memory.matchesPacket 1 i) := by
  let z := Strike.pack (Fifo.tailOps false) y
  have f : Filter.Loaded x (target (Strike.pack (Memory.early 1) (marker z))) (Memory.lead 1) i := h
  have g : Memory.Launch x (Strike.pack (Memory.early 1) (marker z))
      (Filter.phase (Memory.lead 1) i) := ⟨by decide,f.launch⟩
  have r := (Memory.train (cs:=Memory.early 1) (y:=marker z) g).2
  have a := train (cs:=Memory.early 1) (y:=marker z) g
  rw [(Fifo.lengths false).1,(Memory.entered 1 i).2.1] at a
  rw [(Fifo.lengths false).1] at r
  have b := train (cs:=Fifo.tailOps false) (y:=y) (Memory.second (y:=z) r)
  rw [(Fifo.lengths false).2,←run_add] at b
  exact ⟨a,_,b⟩

theorem bell (u : List Bool) :
    Tracks (Fifo.Bell.install.row u) (fun k => Fifo.Bell.signal (held (Fifo.Bell.install.row u) k)) := by
  intro k
  let i := held (Fifo.Bell.install.row u) k
  have r := Fifo.Bell.runs (Fifo.Bell.seed u) k
  have s := Fifo.Bell.read (x:=run (Fifo.Bell.install.row u) (524288*k)) (i:=i)
    (y:=Fifo.path false (finish (Fifo.Bell.supply (k+1))))
    ⟨r.base.trans (Fifo.Bell.controller.assembled Fifo.program k),r.data⟩
  have p := path s
  rw [(Fifo.Bell.layout _ _).2,←run_add] at p
  exact p

theorem report (u : List Bool) (t : Nat) :
    probe (Fifo.Bell.install.row u) t ↔
    single (Fifo.Bell.install.row u) t :=
  equivalent (bell u) (Fifo.Bell.profile u) t

theorem detectsEmpty (u : List Bool) :
    (∃t,probe (Fifo.Bell.install.row u) t) ↔ ∃k,queue (Fifo.Bell.install.row u) k=[] := by
  simp only [report,Fifo.Bell.detectsEmpty]

theorem late (u : List Bool) :
    (∃k,queue (Fifo.Bell.install.row u) k=[]) ↔
    ∃s,∀t,s≤t → ∃v,t≤v ∧ v<t+524288 ∧ probe (Fifo.Bell.install.row u) v := by
  simp only [report,Fifo.Bell.late]

end Rule30.Penta.Toll.East.StrikeGrid.Sparse
