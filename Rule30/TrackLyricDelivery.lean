import Rule30.TrackLyricInterrupt

/-! A local handoff with no command timetable. Two ordinary cells of
the existing 0b tape suffice. Transmitting those cells from successive
queues remains a separate condition on the incoming orbit. -/
namespace Rule30.TrackLyric.Interrupt
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Toll.East.StrikeGrid
open Paired (granted)
open Sender (patch input)
open TrackDuet (pad)
open Release (Before)
open DoubleRelay.Bobbin
open Track.Latch (Emitter table)
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 1500

def presented (x : Row) (j : Nat) (u : Word) :=
  run x (524288*j+69108) 168=pad u 16 ∧ run x (524288*j+69108) 169=pad u 17

theorem delimiter (u : Word) :
    (pad u 16=true ↔ u.length=8) ∧ (u.length=8 → pad u 17=false) := by
  constructor
  · rw [pad,if_pos (show 16%2=0 by decide)]
    split <;> simp_all <;> omega
  intro l
  rw [pad,if_neg (by omega),if_neg (by decide),List.getElem?_eq_none (by omega)]
  rfl

theorem localGate (v u : Word) (j : Nat) (a : j%14=5)
    (h : presented (Heartbeat.install.row v) j u) :
    granted (Heartbeat.install.row v) j ↔ u.length=8 := by
  constructor
  · exact fun e => (delimiter u).1.mp (h.1.symm.trans e.2.1)
  intro l
  exact Heartbeat.adjacent v j a (h.1.trans ((delimiter u).1.mpr l))
    (h.2.trans ((delimiter u).2 l))

theorem fromTape (v u : Word) (j : Nat) (a : j%14=5)
    (h : presented (Heartbeat.install.row v) j u) :
    marker (Heartbeat.install.row v) (524288*(j-1)+70515) ↔ u.length=8 := by
  refine (time v _).trans ?_
  rw [←localGate v u j a h]
  constructor
  · rintro ⟨k,z,l⟩
    have : j=k := by omega
    exact this.symm ▸ z
  exact fun z => ⟨j,z,by omega⟩

def idle (x : Row) (j : Nat) :=
  run x (524288*j+69108) 168=false ∨ run x (524288*j+69116) 165=true

/-- Before the first stop, any armed slot may be idle or present
a queue. Each residue class modulo 40 must keep getting a turn as
long as no grant has occurred. The elapsed waits can be unbounded. -/
def Feeds (P : CTS.Program) (u : Word) (x : Row) :=
  (∀j,j%14=5 → Before (granted x) j →
    idle x j ∨ ∃n,n≤524288*j+69108 ∧ presented x j (line P u n)) ∧
  (∀r,∃j k,j%14=5 ∧ r+40*k≤524288*j+69108 ∧
    (Before (granted x) j → presented x j (line P u (r+40*k))))

theorem latch {P w : Word} {H : Prop} (e : Emitter P w H) (v : Word)
    (h : Feeds (table P) (Weave.input w) (Heartbeat.install.row v)) :
    (∃t,marker (Heartbeat.install.row v) t) ↔ H := by
  refine (signal v).trans ?_
  constructor
  · rintro ⟨k,z⟩
    obtain ⟨j,_,g,b⟩ := Release.earliest z
    rcases h.1 j g.1 b with (low|high)|⟨n,_,r⟩
    · exact False.elim (Bool.false_ne_true (low.symm.trans g.2.1))
    · exact False.elim (Bool.false_ne_true (g.2.2.symm.trans high))
    apply Classical.byContradiction
    intro no
    have l := (localGate v _ j g.1 r).mp g
    have m := TrackAria.silence e no n
    omega
  intro yes
  obtain ⟨r,c⟩ := TrackAria.repeating e yes
  obtain ⟨j,k,a,_,p⟩ := h.2 r
  apply Classical.byContradiction
  intro no
  exact no ⟨j,(localGate v _ j a (p (fun i _ d => no ⟨i,d⟩))).mpr (c k)⟩

theorem untimed (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
    (h : Feeds Track.Latch.Fixed.program (Sender.input p s) ((install aux).row (Sender.input p s))) :
    (∃t,marker ((install aux).row (Sender.input p s)) t) ↔ Two.CM.Terminates p s := by
  have e := Track.Latch.Fixed.correct (Two.CM.program p) (Two.CM.start p s)
  have cast (u : Word) : (install aux).row u=Heartbeat.install.row (patch u (aux u)) :=
    Release.mountRow _ _ _
  rw [cast] at h ⊢
  exact (latch e _ h).trans ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

end Rule30.TrackLyric.Interrupt
