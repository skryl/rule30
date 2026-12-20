import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixed

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
For any supplied stock and carry there is a raw launch with
any specified count. With passive stock, one pulse later the
same boundary represents the predecessor count on precisely the
same supply. A fixed-time operation required to work at both
boundaries is constrained by this overlap.
-/

namespace Field.Machine.Fixed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def preload : Nat → Tape → Tape
  | 0,s => s
  | k+1,s => prefixTape Select.finish (preload k s)

def supply (i : Nat) (c : Bool) (s : Tape) :=
  Rec.concat (Field.head c).testBit 16 (preload i s)

def load (i : Nat) (c : Bool) (s : Tape) :=
  steps (supply i c (reserve (2*i) s)) (12*(2*i))

variable {x s t : Tape} {n i j d w : Nat} {c : Bool} {f : Nat → Registers}

theorem add3 (k : Nat) (hn : 2≤n) (h : Running x n j c) (a : drop x n=preload k s) :
    Running x (n+56*k) (j+3*k) c ∧ drop x (n+56*k)=s := by
  induction k generalizing n j with
  | zero => exact ⟨h,a⟩
  | succ k ih =>
    have u := elapsed (Finite.idle c) hn h a
    rw [show width Select.finish=56 by rfl] at u
    have b : drop x (n+56)=preload k s := endStock (w:=Select.finish) a
    rw [show n+56*(k+1)=n+56+56*k by omega,show j+3*(k+1)=j+3+3*k by omega]
    exact ih (by omega) u b

theorem start (i : Nat) (c : Bool) (s : Tape) :
    Running (supply i c s) (16+56*i) (3*i) c ∧ drop (supply i c s) (16+56*i)=s := by
  have t : Window (supply i c s) 0 (14+2) (Field.head c).testBit := by
    intro k hk
    rw [Nat.zero_add]
    exact if_pos hk
  have h : Running (supply i c s) 16 0 c := by
    refine ⟨rfl,⟨Live.fits_ok t ?_⟩⟩
    cases c <;> decide +kernel
  have e := add3 i (s:=s) (by decide) h (Rec.tail _ _ _)
  rwa [Nat.zero_add] at e

theorem launch (i : Nat) (c : Bool) (s : Tape) :
    Running (load i c s) (16+56*i) i c ∧ drop (load i c s) (16+56*i)=s := by
  obtain ⟨h,a⟩ := start i c (reserve (2*i) s)
  rw [show 3*i=2*i+i by omega] at h
  refine ⟨h.delay,?_⟩
  have r : trace (load i c s) (16+56*i) (12*(2*i))=stack (2*i) := h.pulses.split.1
  rw [load] at r ⊢
  rw [Repeat.before,r,a,reserve,Repeat.packed]

def Port (s t : Tape) (d w : Nat) (c : Bool) (f : Nat → Registers) :=
  ∀{x : Tape} {n i : Nat}, 2≤n → Running x n i c → drop x n=s →
    Running (steps x d) (n+w) (f i).pulses (f i).data ∧
    Same (drop (steps x d) (n+w)) t

theorem adjacent (s₀ : Stable s) (h : Port s t d w c f) (i : Nat) :
    (f (i+1)).pulses=(f i).pulses+1 ∧ (f (i+1)).data=(f i).data := by
  obtain ⟨a,z⟩ := launch (i+1) c s
  obtain ⟨u,b⟩ := h (by omega) a z
  conv at a => arg 3; rw [Nat.add_comm i 1]
  obtain ⟨v,g⟩ := h (by omega) a.delay (a.pulses.split.1.stock z s₀)
  rw [←steps_add,Nat.add_comm (12*1),steps_add] at v g
  have p := positive u v b g
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show 1≤(f (i+1)).pulses by omega)
  rw [e] at u
  obtain ⟨r,q⟩ := unique (by omega) u.delay v
  exact ⟨by omega,q⟩

theorem translation (s₀ : Stable s) (h : Port s t d w c f) (i : Nat) :
    (f i).pulses=(f 0).pulses+i ∧ (f i).data=(f 0).data := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨r,q⟩ := adjacent s₀ h i
    exact ⟨by rw [r,ih.1,Nat.add_assoc],q.trans ih.2⟩

theorem noTest (s₀ : Stable s)
    (e : (f 0).data≠(f 1).data ∨ (f 0).pulses=(f 1).pulses) : ¬Port s t d w c f := by
  intro h
  obtain ⟨a,b⟩ := adjacent s₀ h 0
  rcases e with e|e
  · exact e b.symm
  change (f 1).pulses=(f 0).pulses+1 at a
  rw [e] at a
  exact Nat.ne_of_lt (Nat.lt_succ_self _) a

end Field.Machine.Fixed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
