import Rule30.QueueDialOrbitFront

/-! Path is indexed by packet age and command number for the proof.
The receiver waits for two messages after activation and then
responds only to the incoming bits and external timing signals. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
open Pulse (Word)
open Gong (release)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

open Beacon (Wall)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "root" => Beacon.code.row []

def path (p : CTS.Program) (x : Row) (d : Nat) : Nat → Nat → Wall → Prop
  | 0,t,a => t=d+2 ∧ a=⟨1,d+1⟩
  | n+1,t,a =>
    ∃s f b,path p x d n s f ∧ answer (packet x s)=some b ∧
      ∃u,pop f s b u a ∧ write x (production p (3*n) b) (s+u) t

theorem active (p : CTS.Program) (x : Row) (d n t : Nat) (a : Wall)
    (g : path p x d n t a) :
    a.active t ∧ a.dist=2^(3*n) ∧ d≤t := by
  induction n generalizing t a with
  | zero =>
    obtain ⟨rfl,rfl⟩ := g
    exact ⟨by simp only [Wall.active];omega,rfl,by omega⟩
  | succ n ih =>
    obtain ⟨s,f,b,l,_,u,h,k⟩ := g
    obtain ⟨e,m,z⟩ := ih _ _ l
    obtain ⟨_,rfl⟩ := (popped _ _ _ _ _ e).mp h
    have := causal _ _ _ _ k
    refine ⟨by simp only [Wall.active];omega,?_,by omega⟩
    rw [Nat.mul_succ 3 n,Nat.pow_add _ _ 3,←m]

variable (p : CTS.Program) (w : Word)

abbrev here := path p root (body w)

theorem sound (n t : Nat) (a : Wall) (h : here p w n t a) :
    (∀i<n,flow p w i≠[]) ∧ t=release (3*n) (flow p w n) := by
  induction n generalizing t a with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨fun i g => False.elim (Nat.not_lt_zero i g),
      by simp [release,show flow p w 0=w from rfl]⟩
  | succ n ih =>
    obtain ⟨s,f,b,y,z,l⟩ := h
    obtain ⟨_,g⟩ := ih s f y
    obtain ⟨r,e,_⟩ := active _ _ _ _ _ _ y
    rw [g,decode] at z
    cases k : flow p w n with
    | nil => rw [k] at z;contradiction
    | cons c v =>
      rw [k,List.head?_cons] at z
      obtain rfl := Option.some.inj z
      rw [k] at g
      rw [ForwardLoom.Spur.Walker.symbols p w n c v k]
      exact ⟨fun i q => Gauge.prior p w n (by rw [k];simp) i (by omega),
        ((advanced n _ _ _ _ f _ _ r e g).mp l).1⟩

theorem reaches (n : Nat) (g : ∀i<n,flow p w i≠[]) : ∃t a,here p w n t a := by
  induction n with
  | zero => exact ⟨_,_,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨s,f,y⟩ := ih (fun i l => g i (by omega))
    have h := (sound p w n s f y).2
    obtain ⟨r,e,_⟩ := active _ _ _ _ _ _ y
    cases k : flow p w n with
    | nil => exact False.elim (g n (by omega) k)
    | cons b v =>
      have a : answer (packet root s)=some b := by rw [h,decode,k];rfl
      rw [k] at h
      exact ⟨_,_,s,f,b,y,a,(advanced n _ _ _ _ f _ _ r e h).mpr ⟨rfl,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
