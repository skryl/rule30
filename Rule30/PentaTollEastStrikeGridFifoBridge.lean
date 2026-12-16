import Rule30.PentaTollEastStrikeGridFifoSweep
import Rule30.TrackLyricDelivery

/-! A single data bit suffices to transfer the non-erasing terminal
cycle into both strict FIFO detectors. The delivery hypothesis is
about the actual orbit only while the FIFO is still waiting. No
input obligations survive the first successful pickup. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Bridge
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Track.Latch (Emitter)
open TrackLyric.Interrupt (delimiter)
open TrackDuet (pad)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1000

def atTick (n : Nat) := 524288*(2*n+1)+69108
def bit (P : CTS.Program) (u : Word) (j : Nat) := pad (line P u j) 16

/-- A waiting slot may be idle. A live high must have come from a
real delimiter. If the receiver is still waiting, every residue of
the 40-cycle has an opportunity to transmit its bit. -/
structure Delivery (P : CTS.Program) (u : Word) (x : Row) : Prop where
  source : ∀n,healthy x n → pickup x (2*n+1)=true → ∃j,j≤atTick n ∧ bit P u j=true
  reach : ∀r,∃n k,r+40*k≤atTick n ∧
    (healthy x n → bit P u (r+40*k)=true → pickup x (2*n+1)=true)

variable {x : Row} {k n t : Nat} {P w : Word} {H : Prop}

theorem earlier (q : queue x k=[]) : ∃n,release x n ∧ 2*n+3≤k := by
  obtain ⟨n,z⟩ := (termination x).mp ⟨k,q⟩
  refine ⟨n,z,?_⟩
  apply Classical.byContradiction
  intro f
  by_cases d : k=2*n+2
  · rw [d,(drained x z).1] at q
    contradiction
  have h : healthy x (k/2) := fun j l => ((released x n).mp z).1 j (by omega)
  by_cases p : k%2=0
  · rw [queue,show k=2*(k/2) by omega,(even x _).2.mpr h] at q
    exact (by decide : contents 3≠[]) q
  rw [show k=2*(k/2)+1 by omega,(waiting x _).mpr h] at q
  contradiction

theorem emptyAt (z : release x n) :
    queue x (2*n+3)=[] ∧ ∀j,j<2*n+3 → queue x j≠[] := by
  refine ⟨(drained x z).2 _ (Nat.le_refl _),?_⟩
  intro j l q
  obtain ⟨m,a,b⟩ := earlier q
  have f := ((released x n).mp z).1 m (by omega)
  exact Bool.false_ne_true (f.symm.trans a.2)

theorem first (u : Word) (z : release (Drain.install.row u) n) :
    let x := Drain.install.row u
    let d := 524288*(2*n+3)
    Sparse.probe x (d+70515) ∧ (∀t,t<d+70515 → ¬Sparse.probe x t) ∧
    Sweep.hit x (d+69556) ∧ (∀t,t<d+69556 → ¬Sweep.hit x t) := by
  obtain ⟨q,l⟩ := emptyAt z
  obtain ⟨p,a⟩ := Drain.firstEmpty u _ q l
  refine ⟨p,a,(Sweep.pulse u _).mpr ⟨n+1,by omega,?_⟩,?_⟩
  · rwa [show 2*(n+1)+1=2*n+3 by omega]
  intro t b g
  obtain ⟨m,e,w⟩ := (Sweep.pulse u _).mp g
  exact l (2*m+1) (by omega) w

/-- Each empty boundary has a source command strictly earlier than
the boundary. Its queue has reached the terminal length of eight. -/
theorem cause (h : Delivery (Track.Latch.table P) (Weave.input w) x) (q : queue x k=[]) :
    ∃j,j<524288*k ∧ (line (Track.Latch.table P) (Weave.input w) j).length=8 := by
  obtain ⟨m,z,b⟩ := earlier q
  obtain ⟨c,g⟩ := (released _ _).mp z
  obtain ⟨j,l,p⟩ := h.source _ c g
  exact ⟨j,by unfold atTick at l;omega,(delimiter _).1.mp p⟩

theorem empty (e : Emitter P w H) (h : Delivery (Track.Latch.table P) (Weave.input w) x) :
    (∃k,queue x k=[]) ↔ H := by
  constructor
  · rintro ⟨k,q⟩
    obtain ⟨j,_,g⟩ := cause h q
    apply Classical.byContradiction
    intro no
    have l := TrackAria.silence e no j
    omega
  intro yes
  obtain ⟨r,s⟩ := TrackAria.repeating e yes
  obtain ⟨n,k,_,a⟩ := h.reach r
  rw [termination]
  apply Classical.byContradiction
  intro no
  have c := live x no n
  exact no ⟨n,(released _ _).mpr ⟨c,a c ((delimiter _).1.mpr (s k))⟩⟩

theorem both (e : Emitter P w H) (u : Word)
    (h : Delivery (Track.Latch.table P) (Weave.input w) (Drain.install.row u)) :
    let x := Drain.install.row u
    ((∃t,Sparse.probe x t) ↔ H) ∧ ((∃t,Sweep.hit x t) ↔ H) :=
  ⟨(Drain.detectsEmpty u).trans (empty e h),(Sweep.detectsEmpty u).trans (empty e h)⟩

theorem after (e : Emitter P w H) (u : Word)
    (h : Delivery (Track.Latch.table P) (Weave.input w) (Drain.install.row u)) (t : Nat) :
    let x := Drain.install.row u
    ((∃v,t≤v ∧ Sparse.probe x v) ↔ H) ∧ ((∃v,t≤v ∧ Sweep.hit x v) ↔ H) := by
  obtain ⟨a,b⟩ := both e u h
  refine ⟨⟨fun ⟨v,_,p⟩ => a.mp ⟨v,p⟩,?_⟩,⟨fun ⟨v,_,p⟩ => b.mp ⟨v,p⟩,?_⟩⟩
  · intro yes
    obtain ⟨j,q⟩ := (empty e h).mpr yes
    obtain ⟨v,l,_,_,p⟩ := Drain.listener u q (t:=t+524288*j) (by omega)
    exact ⟨v,by omega,p⟩
  intro yes
  obtain ⟨j,q⟩ := (empty e h).mpr yes
  obtain ⟨v,l,_,_,p⟩ := Sweep.listener u q (t:=t+524288*j) (by omega)
  exact ⟨v,by omega,p⟩

def install := TrackLyric.Release.mount Drain.install

theorem literal (aux : Word → Word) (u : Word) :
    TrackLyric.Sender.East ((install aux).row u) u (aux u) := by
  rw [install,TrackLyric.Release.mountRow]
  exact Drain.east (TrackLyric.Sender.patch u (aux u))

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
    (h : Delivery Track.Latch.Fixed.program (TrackLyric.Sender.input p s) ((install aux).row (TrackLyric.Sender.input p s)))
    (t : Nat) :
    let x := (install aux).row (TrackLyric.Sender.input p s)
    ((∃v,t≤v ∧ Sparse.probe x v) ↔ Two.CM.Terminates p s) ∧
    ((∃v,t≤v ∧ Sweep.hit x v) ↔ Two.CM.Terminates p s) := by
  have e := Track.Latch.Fixed.correct (Two.CM.program p) (Two.CM.start p s)
  have r := (Two.CM.correct p s).trans (Two.CM.partialRun p s)
  rw [install,TrackLyric.Release.mountRow] at h ⊢
  obtain ⟨a,b⟩ := after e _ h t
  exact ⟨a.trans r,b.trans r⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Bridge
