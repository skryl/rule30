import Rule30.QueueDialPinLeap
import Rule30.QueueDialGaugePath

/-! The reader starts at tick four with only the initial length. It calls the pair of taps appropriate to the command number. Calendar updates use the tap result and a rotating program. There are no lookups of queue contents. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

local notation "flow" => HiddenTile.Ivy.Fifo.line

def path (p : CTS.Program) (x : Row) (width : Nat) : Nat → Nat → Nat → Prop
  | 0,t,r => t=4 ∧ r=2^(3*width)
  | n+1,t,r =>
    ∃s q b d,path p x width n s q ∧ sample x s (3*n)=some b ∧
      lapse (2^(3*n)) q b (production p (3*n) b) d r ∧ t=s+d

variable (p : CTS.Program) (w : Word)

abbrev here := path p (seed w) w.length

def valid (n t r : Nat) :=
  body w+t=focus (3*n) (flow p w n) ∧ r=span (3*n) (flow p w n)

theorem initial : valid p w 0 4 (2^(3*w.length)) := by
  simp [valid,focus,span,show flow p w 0=w from rfl]

theorem input {n t r : Nat} (h : valid p w n t r) :
    sample (seed w) t (3*n)=(flow p w n).head? := physical h.1

theorem step {n t r : Nat} (h : valid p w n t r) (b : Bool) (v : Word)
    (e : flow p w n=b::v) (d u : Nat) :
    lapse (2^(3*n)) r b (production p (3*n) b) d u ↔ valid p w (n+1) (t+d) u := by
  obtain ⟨f,g⟩ := h
  rw [valid,←Nat.add_assoc,f,ForwardLoom.Spur.Walker.symbols p w n b v e,g,e,
    show 3*(n+1)=3*n+3 by omega,advance]

theorem sound (n t r : Nat) (h : here p w n t r) :
    (∀i<n,flow p w i≠[]) ∧ valid p w n t r := by
  induction n generalizing t r with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨fun i g => False.elim (Nat.not_lt_zero i g), initial p w⟩
  | succ n ih =>
    obtain ⟨s,q,b,d,y,z,l,rfl⟩ := h
    obtain ⟨_,f⟩ := ih s q y
    rw [input p w f] at z
    cases e : flow p w n with
    | nil => rw [e] at z;contradiction
    | cons a v =>
      rw [e,List.head?_cons] at z
      obtain rfl := Option.some.inj z
      exact ⟨fun i g => Gauge.prior p w n (by rw [e];simp) i (by omega),
        (step p w f a v e d r).mp l⟩

theorem reaches (n : Nat) (g : ∀i<n,flow p w i≠[]) : ∃t r,here p w n t r := by
  induction n with
  | zero => exact ⟨_,_,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨t,r,h⟩ := ih (fun i l => g i (by omega))
    have f := (sound p w n t r h).2
    cases e : flow p w n with
    | nil => exact False.elim (g n (by omega) e)
    | cons b v =>
      have q : body w+t≤focus (3*(n+1)) (flow p w (n+1)) := by
        rw [f.1,ForwardLoom.Spur.Walker.symbols p w n b v e,e,show 3*(n+1)=3*n+3 by omega]
        exact Nat.le_trans (Nat.le_add_right ..)
          (by rw [pop];exact sufficient ..)
      obtain ⟨d,x⟩ := Nat.exists_eq_add_of_le q
      have k : valid p w (n+1) (t+d) (span (3*(n+1)) (flow p w (n+1))) :=
        ⟨by rw [←Nat.add_assoc,x],rfl⟩
      exact ⟨_,_,t,r,b,d,h,by rw [input p w f,e];rfl,(step p w f b v e d _).mpr k,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
