import Rule30.CouplerSurgeLaunch

/-! Every qualifying head on the fixed Twin compiler either
has unbounded westbound contacts or stops the signal at every
attempt. The marker is still a command-clock qualification. -/
namespace Rule30.Coupler.Surge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
open Rotor.Front.Pair.Compass
open Queue (Panel panel launch)
open Queue.Flare.Focus.Path (elapsed reaches)
open Weave.QueueRun (seed)
open Return (prog atStep)
open Beacon (Fires tap)
open HeadContact (Clear)
set_option maxHeartbeats 320000
set_option maxRecDepth 6200
set_option Elab.async false

variable {P u : Word} {j : Nat} {b : Bool}
open Queue.Flare.Focus.Path (live)
open Weave.Counter (Program)


def Reception (P u : Word) (j n : Nat) := Hit (rail P u j n) (station P u j n) (lag P j)

structure Sends (P u : Word) (j : Nat) : Prop where
  fires : Fires P u j false
  every : ∀n, Reception P u j n
  veto : ∀n,¬Hit (cut P u j n) (station P u j n) (lag P j)
  again : ∀r N,∃n,N<n ∧ Train P u j n r
  active : ∀k, live (prog P) (Weave.input u) k → j<k →
    ∃n,tick P u j n=(plate P).P*age P u k ∧ Train P u j n ((3*k-(3*j+3))/2)

theorem sends (f : Fires P u j false) : Sends P u j :=
  ⟨f,fun n => (observation f n).mpr rfl,quietAfter f,anywhere f,fun _ h l => physical f h l⟩

theorem late (P u : Word) (j n : Nat) : n≤tick P u j n := by
  have p : 0<(plate P).P := (plate P).e.positive _
  have t : 0<scale j := Nat.two_pow_pos _
  unfold tick
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ t)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ p))

theorem arbitrary (f : Sends P u j) (r N : Nat) :
    ∃n,N<tick P u j n ∧ Train P u j n r ∧
      ¬Hit (cut P u j n) (station P u j n) (lag P j) := by
  obtain ⟨n,e,t⟩ := f.again r N
  exact ⟨n,Nat.lt_of_lt_of_le e (late ..),t,f.veto n⟩

def index (i : Nat) := 8*i+12+16777241
def selected (u : Word) (i : Nat) := Gate.Marker Track.Twin.Fixed.P u (8*i)

variable {m : Nat} (p : Program (Fin m)) (z : Two.Config (Fin m))

theorem sender (d : Halts (Two.step p) (Two.stopped p) z) :
    ∃i,selected (Beacon.raw p z) i ∧ Sends Track.Twin.Fixed.P (Beacon.raw p z) (index i) := by
  obtain ⟨i,_,_,w,l,_⟩ := Gate.witness p z d
  have t : Gate.Marker Track.Twin.Fixed.P (Beacon.raw p z) (8*i) := by
    rw [←Beacon.width.2] at w
    apply ((Gate.valid Beacon.board (P:=Track.Twin.Fixed.P) (u:=Beacon.raw p z)
      (s:=Gate.rawHeads Track.Twin.Fixed.P (Beacon.raw p z)) (fun _ _ => rfl) (by omega)
      (by rw [Beacon.width.2];exact l.1)).mp w).1
  exact ⟨i,t,sends l⟩

theorem silent (d : ¬Halts (Two.step p) (Two.stopped p) z) (i : Nat)
    (g : selected (Beacon.raw p z) i) :
    Fires Track.Twin.Fixed.P (Beacon.raw p z) (index i) true ∧
    ∀n, ¬Reception Track.Twin.Fixed.P (Beacon.raw p z) (index i) n := by
  obtain ⟨f,t⟩ := Track.Twin.compact_correct Universal.program (Universal.initial p z)
  have r := Gate.rewrites Beacon.board _ (Track.Twin.nonempty Universal.program)
    (Beacon.board.represents _ (Track.Twin.present (Universal.initial p z))) f
    (mt (t.trans (Universal.fixed p z)).mp d) g
  rw [Beacon.width.2] at r
  exact ⟨r,fun n e => Bool.false_ne_true ((observation r n).mp e).symm⟩

theorem fixed :
    (∃i n,selected (Beacon.raw p z) i ∧ Reception Track.Twin.Fixed.P (Beacon.raw p z) (index i) n)
      ↔ Halts (Two.step p) (Two.stopped p) z := by
  constructor
  · rintro ⟨i,n,g,w⟩
    exact Classical.byContradiction (fun d => (silent p z d i g).2 n w)
  intro d
  obtain ⟨i,g,w⟩ := sender p z d
  exact ⟨i,0,g,w.every _⟩

end Rule30.Coupler.Surge
