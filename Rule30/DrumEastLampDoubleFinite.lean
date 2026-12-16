import Rule30.DrumEastLampDoubleBound

/-! Finite words on the nine-slot transducer. Repeating western
control produces no extra hits forever. On a finite patch between
zeros, all ticks through a stated horizon are certified. -/
namespace Rule30.DrumEast.Lamp.Branch.Double
open Stream.Reader (view)
open Rotor.Front.Pulse (eventuallyRepeats)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def finite (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat) :=
  row (stop (program fs s) (9*n)) a b (fun _ => false)

def patch (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat) : Row := fun i =>
  if -10641-112860*(n:Int)≤i then finite fs s a b n i else false

variable (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat)

theorem backgrounds :
    eventuallyRepeats (finite fs s a b n) ∧ ∀i,698≤i → finite fs s a b n i=false :=
  ⟨periodic ..,fun i hi => eastern _ _ _ (fun _ => false) i hi⟩

theorem support (i : Int) (h : i< -10641-112860*(n:Int) ∨ 698≤i) :
    patch fs s a b n i=false := by
  rw [patch]
  split
  · exact (backgrounds fs s a b n).2 i (by omega)
  rfl

theorem finiteLiteral (j : Nat) (l : j<n) :
    let u := -35626-112860*(j:Int)
    let v := -73246-112860*(j:Int)
    let x := finite fs s a b n
    let y := patch fs s a b n
    (x u=s j ∧ x v=s j) ∧ (y u=s j ∧ y v=s j) := by
  have h (i : Nat) (r : i=2 ∨ i=5) :
      finite fs s a b n (-10546-12540*((9*j+i:Nat):Int))=s j := by
    have e := command fs s j i r
    have g : stop (program fs s) (9*n) (9*j+i)=program fs s (9*j+i) := by
      rw [stop,if_pos (by omega)]
    rw [finite,Branch.literal _ _ _ _ _ (by rw [g];exact e.1),g]
    exact e.2
  have c := h 2 (Or.inl rfl)
  have d := h 5 (Or.inr rfl)
  rw [show -10546-12540*((9*j+2:Nat):Int)= -35626-112860*(j:Int) by omega] at c
  rw [show -10546-12540*((9*j+5:Nat):Int)= -73246-112860*(j:Int) by omega] at d
  dsimp only
  rw [patch,patch,if_pos (by omega),if_pos (by omega)]
  exact ⟨⟨c,d⟩,c,d⟩

theorem finiteHits (t : Nat) (accept : Pair → Bool) :
    test accept (view (finite fs s a b n) t)=true ↔
      ∃j,j<n ∧ t=tick j ∧ accept (runState fs s a b (j+1))=true := by
  rw [finite,stopped,accepts]
  constructor
  · rintro ⟨q,i,e,h⟩
    exact ⟨i,by unfold tick at e;omega,e,h⟩
  rintro ⟨i,l,e,h⟩
  exact ⟨by unfold tick at e;omega,i,e,h⟩

theorem patchHits (t : Nat) (l : t≤7247+77220*n) (accept : Pair → Bool) :
    test accept (view (patch fs s a b n) t)=true ↔
      ∃j,j<n ∧ t=tick j ∧ accept (runState fs s a b (j+1))=true := by
  have u : Stream.Reader.Near (view (patch fs s a b n) t) (view (finite fs s a b n) t) := by
    intro i lo _
    apply light_cone
    intro k h _
    rw [patch,if_pos (by unfold Stream.Reader.path at h;omega)]
  rw [localTest u,finiteHits]

end Rule30.DrumEast.Lamp.Branch.Double
