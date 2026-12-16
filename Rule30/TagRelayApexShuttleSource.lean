import Rule30.TagRelayApexShuttle

/-! An input is admitted by the initial scan of one positions, before
any source command runs. Every source prefix up to first exhaustion
has the same current write phase and pending positions as the physical
register after the corresponding number of high digits. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle
open ForwardLoom.Bobbin
open Fifo (State pop scan)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def index (s : State) :=
  ((List.finRange 16).find? (fun i => used 0 i && decide (fifo 0 i=s))).getD 5

def Admitted (s : State) := ∃i : Nibble,used 0 i=true ∧ fifo 0 i=s
def startPhase (w : Word) := index (scan 0 w)
def Accepts (w : Word) := Admitted (scan 0 w)

theorem computed (i : Nibble) (h : used 0 i=true) : index (fifo 0 i)=i := by
  decide +revert +kernel

theorem conditions {s : State} (a : Admitted s) :
    used 0 (index s)=true ∧ fifo 0 (index s)=s := by
  obtain ⟨i,l,rfl⟩ := a
  rw [computed i l]
  exact ⟨l,rfl⟩

theorem covered (w : Word) : Accepts w ↔ fifo 0 (startPhase w)=scan 0 w := by
  refine ⟨fun a => (conditions a).2,fun a => ⟨startPhase w,?_,a⟩⟩
  have h : ∀s : State,used 0 (index s)=true := by
    intro s
    by_cases l : Admitted s
    · exact (conditions l).1
    have z : (List.finRange 16).find? (fun i => used 0 i && decide (fifo 0 i=s))=none := by
      apply List.find?_eq_none.mpr
      intro i _
      simp only [Bool.not_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      exact fun b => l ⟨i,b⟩
    rw [index,z]
    rfl
  exact h _

def highs (w : Word) : Nat → Nat
  | 0 => 0
  | n+1 => if (line source w n).head?.getD false then highs w n+1 else highs w n

theorem exact_scan (w : Word) (t : Nat)
    (p : ∀j,j<t → line source w j≠[]) :
    Fifo.read w t=pops (scan 0 w) (highs w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have z := ih (fun j l => p j (by omega))
    rw [highs]
    cases h : line source w t with
    | nil => exact False.elim (p t (by omega) h)
    | cons b u =>
      cases b with
      | false =>
        rw [if_neg (by simp),←z,Fifo.read,Fifo.read,HiddenTile.Ivy.Fifo.tick,h,Fifo.phase.add]
        rfl
      | true =>
        rw [if_pos (show (true::u).head?.getD false=true from rfl),pops,←z]
        exact (Fifo.advance (m:=0) (v:=u) (t:=t) h).2.2

variable {x : Row} {w : Word}

theorem trace (g : Prepared x (startPhase w)) (a : Accepts w) (t : Nat)
    (p : ∀j,j<t → line source w j≠[]) :
    fifo (slot (highs w t)) (Spool.read (run x (541959*highs w t)))=Fifo.read w t := by
  rw [observe g,(covered w).mp a,exact_scan w t p]

theorem halts (g : Prepared x (startPhase w)) (a : Accepts w) :
    Stamp.detector.eventually x ↔ ∃t,line source w t=[] := by
  rw [←exhaust w,←(covered w).mp a]
  constructor
  · rintro ⟨t,z⟩
    obtain ⟨n,_,l⟩ := (all_ticks g _).mp z
    exact ⟨n,l⟩
  rintro ⟨n,h⟩
  exact ⟨_,(all_ticks g _).mpr ⟨n,rfl,h⟩⟩

/-- One common pair of periodic exteriors. The input changes only
the eastern phase, with an initial scan that does not run the source. -/
theorem encoding : ∃u : Encoding,∀w,Accepts w →
    Prepared (u.row w) (startPhase w) := by
  obtain ⟨u,h⟩ := repeating.encoding (by decide) startPhase
  exact ⟨u,fun _ a => ⟨h _,(conditions a).1⟩⟩

theorem realization : ∃u : Encoding,∀w,Accepts w →
    (∀n,fifo (slot n) (Spool.read (run (u.row w) (541959*n)))=pops (scan 0 w) n) ∧
    (∀t,Stamp.detector.fires (run (u.row w) t) ↔
      ∃n,t=541959*n ∧ (pops (scan 0 w) n).ones=[]) ∧
    (Stamp.detector.eventually (u.row w) ↔ ∃t,line source w t=[]) := by
  obtain ⟨u,h⟩ := encoding
  refine ⟨u,fun v a => ⟨?_,?_,halts (h _ a) a⟩⟩
  · intro n
    rw [observe (h v a),(covered v).mp a]
  intro t
  rw [all_ticks (h v a),(covered v).mp a]

end Rule30.TagRelay.Apex.Pin.Shuttle
