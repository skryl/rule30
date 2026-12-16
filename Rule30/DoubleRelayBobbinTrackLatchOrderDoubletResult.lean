import Rule30.DoubleRelayBobbinTrackLatchOrderDoubletCycle
import Rule30.DoubleRelayBobbinTrackLatchBellRead

/-! High-only communication on the literal, input-separated orbit.
The input to the observer consists of unlabelled dates only. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Doublet
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur (heads)
open Rotor.Front.Pair.Compass
open Miss (T U F later)
open Sparse (W Gain)
set_option Elab.async false
variable {P v : Word} {H : Prop} {a b c j : Nat}

variable {r y : Nat → Nat}

abbrev A (P v : Word) := absolute (table P) (Weave.input v)

def Cell (P v : Word) (i : Nat) :=
  let p := table P
  let w := Weave.input v
  Ruler.frame ((TrackOrigin.literal p).row w) (A P v i)
    ((TrackOrigin.board p w).tap (3*(i/2)+1))

theorem cell (h : Emitter P v H) (i : Nat) :
    Cell P v i=true ↔ High (initial P v) (i/2) := by
  have u : line (table P) (Weave.input v) (i/2)≠[] := h.ongoing _
  exact (congrArg (· = true) (literal _ _ i u)).to_iff.trans (Bell.head _ _ _)

theorem transfer (h : Emitter P v H) (g : Gain (A P v) r y) :
    Gain (D P v) r y := by
  have m : ∀ k,line (table P) (Weave.input v) k≠[] := h.ongoing
  have z : A P v = fun i => TrackOrigin.age (table P) (Weave.input v) +
      2^((Weave.input v).length+1)*D P v i := funext fun i => scaled _ _ i (m _)
  rw [z] at g
  exact Sparse.affine (Nat.two_pow_pos _) _ g

def Pairs (r : Nat → Nat) :=
  ∀t,∃i,t≤i ∧ r i%2=0 ∧ r (i+1)=r i+1

theorem intact (h : Emitter P v H) (s : ∀i,r i<r (i+1)) (q : ∀i,Cell P v (r i)=true)
    (p : Pairs r) : Intact P v r := by
  intro t
  obtain ⟨i,l,k,m⟩ := p (2*t)
  have w := Sparse.lower s 0 i
  rw [Nat.zero_add] at w
  exact ⟨i,r i/2,by omega,by omega,by omega,(cell h _).mp (q i)⟩

def supply (P v : Word) (start i : Nat) := 2*Bell.indices P v start (i/2)+i%2

theorem ready (h : Emitter P v H) (start : Nat) :
    let f := supply P v start
    (∀i,f i<f (i+1)) ∧ (∀i,Cell P v (f i)=true) ∧ Pairs f := by
  have a := Bell.honest h start
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold supply
    have q := (a (i/2)).2.2.1
    by_cases t : i%2=0
    · rw [show (i+1)/2=i/2 by omega];omega
    rw [show (i+1)/2=i/2+1 by omega];omega
  · intro i
    rw [cell h,supply,show (2*Bell.indices P v start (i/2)+i%2)/2=
        Bell.indices P v start (i/2) by omega]
    exact (a _).1
  intro i
  refine ⟨2*i,by omega,?_,?_⟩
  · unfold supply;omega
  unfold supply
  rw [show (2*i+1)/2=2*i/2 by omega];omega

theorem reports (h : Emitter P v H) (s : ∀i,r i<r (i+1)) (q : ∀i,Cell P v (r i)=true)
    (p : Pairs r) (g : Gain (A P v) r y) (t : Nat) : (∃i,t≤i ∧ Hit y i) ↔ H :=
  recurring h s (transfer h g) (intact h s q p) t

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n))

theorem fixed (s : ∀i,r i<r (i+1)) (q : ∀i,Cell Fixed.P (Fixed.word p z) (r i)=true)
    (u : Pairs r) (g : Gain (A Fixed.P (Fixed.word p z)) r y) (t : Nat) :
    (∃i,t≤i ∧ Hit y i) ↔ Halts (Two.step p) (Two.stopped p) z :=
  reports (Fixed.correct p z) s q u g t

theorem script (s : ∀i,r i<r (i+1)) (q : ∀i,Cell Script.P (Script.word p z) (r i)=true)
    (u : Pairs r) (g : Gain (A Script.P (Script.word p z)) r y) (t : Nat) :
    (∃i,t≤i ∧ Hit y i) ↔ Halts (Two.step p) (Two.stopped p) z :=
  reports (Script.correct p z) s q u g t

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Doublet
