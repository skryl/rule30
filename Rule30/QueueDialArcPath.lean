import Rule30.QueueDialArcAppend

/-! A scan at the end of the previous operation supplies the next
selected depth. Only the last depth, the deepest previous discrepancy
and one two-valued factor persist between commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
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

def path (p : CTS.Program) (x : Row) (m : Nat) : Nat → Nat → Nat → Nat → Prop
  | 0,t,z,k => Glint.start x m t ∧ z=0 ∧ k=1
  | n+1,t,z,k =>
    ∃s q f,path p x m n s q f ∧
      ∃b a u,pop x q f s z b a u ∧ k=factor b ∧ write x a (production p (3*n) b) u t

variable (p : CTS.Program) (w : Word)

abbrev here := path p (seed w) (Anchor.span w)

theorem sound (n t z k : Nat) (h : here p w n t z k) :
    (∀i<n,flow p w i≠[]) ∧ t=release (3*n) (flow p w n) ∧ set (seed w) n z k := by
  induction n generalizing t z k with
  | zero =>
    obtain ⟨a,rfl,rfl⟩ := h
    exact ⟨fun i g => False.elim (Nat.not_lt_zero i g),(Glint.opening ..).mp a,start w⟩
  | succ n ih =>
    obtain ⟨s,q,f,y,g⟩ := h
    obtain ⟨_,rfl,a⟩ := ih _ _ _ y
    cases e : flow p w n with
    | nil =>
      rw [e] at g
      obtain ⟨_,_,_,u,_⟩ := g
      exact False.elim (live w a _ _ _ _ u)
    | cons c v =>
      rw [e,advanced w p a] at g
      obtain ⟨rfl,rfl,rfl⟩ := g
      rw [ForwardLoom.Spur.Walker.symbols p w n _ v e]
      exact ⟨fun i b => Gauge.prior p w n (by rw [e];simp) i (by omega),rfl,renew ..⟩

theorem reaches (n : Nat) (g : ∀i<n,flow p w i≠[]) :
    ∃q f,here p w n (release (3*n) (flow p w n)) q f := by
  induction n with
  | zero => exact ⟨_,_,(Glint.opening ..).mpr rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨q,f,h⟩ := ih (fun i l => g i (by omega))
    have a := (sound p w n _ q f h).2.2
    cases e : flow p w n with
    | nil => exact False.elim (g n (by omega) e)
    | cons c v =>
      rw [ForwardLoom.Spur.Walker.symbols p w n _ v e]
      rw [e] at h
      exact ⟨_,_,_,q,f,h,(advanced w p a c v _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩

theorem exactPath (n t : Nat) :
    (∃z k,here p w n t z k) ↔ Glint.here p w n t := by
  rw [Glint.invariant]
  constructor
  · rintro ⟨z,k,g⟩
    obtain ⟨h,e,_⟩ := sound p w n t z k g
    exact ⟨h,e⟩
  rintro ⟨g,rfl⟩;exact reaches p w n g

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
