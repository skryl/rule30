import Rule30.CouplerGateResult

/-! Only the moving row and the fixed header dimensions enter
this version. The unbounded moving Queue observer still decides
where launches are. There is no new sweep-boundary test. -/
namespace Rule30.Coupler.Gate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine letter middle record clock)
open Track (machine)
open Return (table prog begin atStep)
set_option maxHeartbeats 450000
set_option maxRecDepth 7400
set_option Elab.async false
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (live)
variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
variable {P u : Word} {w : List α} {s : Nat → Bool}
open Queue (board panel Panel Event ticks data)
open Queue.Flare.Focus.Path (state)
open Weave.QueueRun (seed)

def Sample (d : Nat) (x : Row) (b : Bool) :=
  let q := board d x
  ∃j t,q.touch x j ∧ q.First x (q.clear j) t ∧ q.after x t (q.tap (j+1))=(!b)

inductive Trace (d : Nat) (x : Row) (s : Nat → Bool) : Nat → Row → Prop where
  | zero : Trace d x s 0 x
  | more {i y t} : Trace d x s i y → Event 8 d y false t → Sample d y (s i) →
      Trace d x s (i+1) (Ruler.frame y (ticks d y t))

def test (d gap : Nat) (x : Row) :=
  ∃i s y, Trace d x s (8*i+12+gap+1) y ∧ window gap s (8*i)=true

def width (P : Word) := (data (prog P)).length

theorem single {p : CTS.Program} {z : CTS.Config p} {x : Row}
    (h : Queue.State z x) (l : z.tape≠[]) (b : Bool) :
    Sample (data p).length x b ↔ b=z.tape.headD false := by
  obtain ⟨j,_,rfl⟩ := h
  rw [Sample,(Queue.hardware ..).1]
  obtain ⟨a,v,m⟩ := List.exists_cons_of_ne_nil l
  rw [m,Queue.install]
  have y : (panel p).First ((panel p).deck j (a::v)) ((panel p).clear j) (2^j) :=
    Panel.firstClear _ (Queue.aligned ..)
  have q : (panel p).after ((panel p).deck j (a::v)) (2^j) ((panel p).tap (j+1))=(!a) := by
    rw [Panel.deck,Panel.clock,Beacon.gain]
  constructor
  · rintro ⟨k,t,e,g,w⟩
    have r : k=j := (panel p).unique e ((panel p).touched ..)
    subst k
    obtain rfl : t=2^j := (panel p).firstUnique g y
    rw [q] at w
    exact (Bool.not_inj w).symm
  intro d
  exact ⟨_,_,(panel p).touched ..,y,by rw [d];exact q⟩

theorem follows {x : Row} {k : Nat} (t : Trace (width P) (seed (machine P) u) s k x) :
    Queue.State (state (prog P) (Weave.input u) k) x ∧ ∀j,j<k → s j=rawHeads P u j := by
  induction t with
  | zero => exact ⟨Queue.ready _ _,fun j e => False.elim (by omega)⟩
  | @more i y t _ e g ih =>
    obtain ⟨h,v⟩ := ih
    obtain ⟨b,d,_,z,m,q⟩ := Queue.command h
    obtain ⟨rfl,rfl⟩ := (z ..).mp e
    refine ⟨?_,?_⟩
    · rw [Queue.Flare.Focus.Path.successor]
      exact q rfl
    intro j l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|l
    · exact (single h (fun a => Bool.false_ne_true (m.mpr a)) _).mp g
    exact v _ l

theorem built {k : Nat} (l : live (prog P) (Weave.input u) k) :
    ∃x,Trace (width P) (seed (machine P) u) (rawHeads P u) k x := by
  induction k with
  | zero => exact ⟨_,.zero⟩
  | succ k ih =>
    obtain ⟨x,t⟩ := ih (fun i y => l i (by omega))
    have h := (follows t).1
    obtain ⟨b,d,_,z,m,_⟩ := Queue.command h
    have y := l k (by omega)
    exact ⟨_,.more t ((z ..).mpr ⟨(Bool.eq_false_iff.mpr (mt m.mp y)).symm,rfl⟩)
      ((single h y _).mpr rfl)⟩

end Rule30.Coupler.Gate
