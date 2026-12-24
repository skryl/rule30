import Rule30.CouplerStripeSpliceTransfer
import Rule30.CouplerStripeSplicePath

/-! A physical two-stage action, including the receiver before
contact, the computed pin on contact and all movements selected by it. -/
namespace Rule30.WriteChain.Splice
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Carries (x : Row) (k m w : Nat) (b : Bool) : Prop where
  seen : run x (writeTime k) (pin m)=b
  launch : run x (writeTime k)=seed (arm m b (payload x k m w))
  length : (payload x k m w).length=span k w
  tests : ∀j≤steps m,
    let y := run x (writeTime k+clock j)
    (y (2*↑j+13)=true ↔ j=steps m) ∧ y (↑(pin m)-↑(clock j))=b
  times : ∀j≤steps m,∀d,
    aligned (run x (writeTime k+clock j+d)) (5+j) ↔ (if j=steps m then pause b else 2)≤d
  record : ∀j≤steps m,
    let v := payload x k m w
    Paint (run x (writeTime k+clock j)) (5+j) (state m j b v) ∧
      rewind (state m j b v) (clock j)=arm m b v
  ongoing : ∀n,Live (arm m b (payload x k m w)) n

variable {p : Code} {i k : Nat}

theorem carries (m w : Nat) (h : First (Relay.tail p i) k) :
    Carries (box p i k m w) k m w (result (p i) (p (i+1+k))) := by
  have g := transfer m w h
  dsimp only at g
  refine ⟨switch m w h,g,gatherSize ..,?_,?_,?_,(stamped _ _ _).live⟩
  · intro j l
    dsimp only
    rw [run_add,g]
    exact sample _ _ _ _ l
  · intro j l d
    rw [Nat.add_assoc,run_add,g]
    exact release _ _ _ _ l _
  intro j l
  dsimp only
  let v := payload (box p i k m w) k m w
  let b := result (p i) (p (i+1+k))
  have q := running (arm m b v) (clock j)
  obtain ⟨a,c,e⟩ := count m b v j l
  rw [a,c] at q
  rw [run_add,g]
  exact ⟨q,e⟩

def taps (x : Row) (k m t : Nat) (j : Int) :=
  ray x t (source k m+j)

structure Receiver (x : Row) (k m : Nat) (r s : Bits) : Prop where
  before : Drives x (source k m) (drive r) (writeTime k)
  contact : ∀t,6≤t → t≤date k → (taps x k m t 5=true ↔ t=date k)
  operands : taps x k m (date k+1) 0=r.1 ∧ taps x k m (date k+1) 1=r.2 ∧
    taps x k m (date k+1) 2=s.1
  gate : run x (writeTime k) (pin m)=
    localRule (taps x k m (date k+1) 0) (taps x k m (date k+1) 1) (taps x k m (date k+1) 2)
  joint : taps x k m (writeTime k) 3=(s.1 && s.2)
  second : taps x k m (writeTime k+1) 1=(r.2 ^^ (s.1 && !s.2))

theorem receiver (m w : Nat) (h : First (Relay.tail p i) k) :
    Receiver (box p i k m w) k m (p i) (p (i+1+k)) := by
  have v := Relay.write h
  have g := (Relay.reported h).1
  have z (t : Nat) (a : t≤writeTime k+1) (j : Int) (b : 0≤j) (c : j≤7) :
      taps (box p i k m w) k m t j=ray (Relay.row p i) t (5+j) :=
    throughout _ _ _ _ _ t a j b c
  have o := z (date k+1) (by unfold writeTime;omega)
  have d := z (writeTime k) (by omega)
  refine ⟨forced m w h,?_,?_,?_,?_,?_⟩
  · intro t a b
    rw [z t (by unfold writeTime;omega) 5 (by decide) (by decide),
      show (5:Int)+5=10 by decide,ray,offset,Int.add_comm 10]
    change signal (Relay.row p i) t=true ↔ t=date k
    by_cases e : t=date k
    · subst t;exact ⟨fun _ => rfl,fun _ => g.2.1⟩
    rw [g.2.2 t a (by omega)]
    simp [e]
  · rw [o 0 (by decide) (by decide),o 1 (by decide) (by decide),o 2 (by decide) (by decide)]
    exact v.inputs
  · rw [switch m w h,o 0 (by decide) (by decide),o 1 (by decide) (by decide),
      o 2 (by decide) (by decide),Int.add_zero,show (5:Int)+1=6 by decide,
      show (5:Int)+2=7 by decide,v.inputs.1,v.inputs.2.1,v.inputs.2.2]
    rfl
  · rw [d 3 (by decide) (by decide)]
    exact v.joint
  rw [z _ (Nat.le_refl _) 1 (by decide) (by decide)]
  exact v.second

end Rule30.WriteChain.Splice
