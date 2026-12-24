import Rule30.QueueDialGlintCommand

/-! The probe of Anchor passes the left endpoint on its westward
path. Two sites later start the first command. Here n only indexes
successive operations and the finite cyclic table. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
open Pulse (Word)
open Gong (release)
open Ruler (frame)
local notation "seed" => Anchor.seed
local notation "depth" => Anchor.depth
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

local notation "flow" => HiddenTile.Ivy.Fifo.line

def start (x : Row) (m t : Nat) :=
  ∃a,Anchor.trigger x a ∧ a+2≤t ∧ (-2-(t:Int) = -(m:Int)-2)

theorem opening (w : Word) (t : Nat) :
    start (seed w) (Anchor.span w) t ↔ t=release 0 w := by
  simp only [start,Anchor.first,Anchor.span,release,Nat.pow_zero,Nat.one_mul]
  constructor
  · rintro ⟨a,l,g,e⟩;omega
  exact fun h => ⟨_,twice w,by omega,by omega⟩

def path (p : CTS.Program) (x : Row) (m : Nat) : Nat → Nat → Prop
  | 0,t => start x m t
  | n+1,t =>
    ∃s b,path p x m n s ∧
      ∃u,pop x s b u ∧ write x (production p (3*n) b) u t

variable (p : CTS.Program) (w : Word)

abbrev here := path p (seed w) (Anchor.span w)

theorem sound (n t : Nat) (h : here p w n t) :
    (∀i<n,flow p w i≠[]) ∧ t=release (3*n) (flow p w n) := by
  induction n generalizing t with
  | zero =>
    exact ⟨fun i g => False.elim (Nat.not_lt_zero i g),(opening ..).mp h⟩
  | succ n ih =>
    obtain ⟨s,b,y,u,z,l⟩ := h
    obtain ⟨_,rfl⟩ := ih s y
    cases k : flow p w n with
    | nil =>
      obtain ⟨q,g,e,_⟩ := z
      rw [decoded _ _ _ _ g,k] at e;contradiction
    | cons c v =>
      rw [k,popped] at z
      obtain ⟨rfl,rfl⟩ := z
      rw [written] at l
      rw [ForwardLoom.Spur.Walker.symbols p w n _ v k]
      exact ⟨fun i q => Gauge.prior p w n (by rw [k];simp) i (by omega),l⟩

theorem reaches (n : Nat) (g : ∀i<n,flow p w i≠[]) :
    here p w n (release (3*n) (flow p w n)) := by
  induction n with
  | zero => exact (opening ..).mpr rfl
  | succ n ih =>
    have h := ih (fun i l => g i (by omega))
    cases k : flow p w n with
    | nil => exact False.elim (g n (by omega) k)
    | cons b v =>
      rw [ForwardLoom.Spur.Walker.symbols p w n _ v k]
      rw [k] at h
      exact ⟨_,b,h,_,(popped ..).mpr ⟨rfl,rfl⟩,(written ..).mpr rfl⟩

theorem invariant (n t : Nat) :
    here p w n t ↔ (∀i<n,flow p w i≠[]) ∧ t=release (3*n) (flow p w n) := by
  refine ⟨sound p w n t,?_⟩
  rintro ⟨g,rfl⟩;exact reaches p w n g

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
