import Rule30.DrumEastLampShortBound

/-! Finite words on the 11-slot transducer. Repeating western
control produces no extra hits forever. On a finite patch between
zeros, all ticks through a stated horizon are certified. -/
namespace Rule30.DrumEast.Lamp.Branch.Short
open Stream.Reader (view)
open Rotor.Front.Pulse (eventuallyRepeats)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def finite (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat) :=
  row (stop (fast fs s) (11*n)) a b (fun _ => false)

def patch (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat) : Row := fun i =>
  if -10641-137940*(n:Int)≤i then finite fs s a b n i else false

variable (fs : Tables) (s : Nat → Bool) (a b : Bool) (n : Nat)

theorem backgrounds :
    eventuallyRepeats (finite fs s a b n) ∧ ∀i,698≤i → finite fs s a b n i=false :=
  ⟨periodic ..,fun i hi => eastern _ _ _ (fun _ => false) i hi⟩

theorem support (i : Int) (h : i< -10641-137940*(n:Int) ∨ 698≤i) :
    patch fs s a b n i=false := by
  rw [patch]
  split
  · exact (backgrounds fs s a b n).2 i (by omega)
  rfl

theorem finiteLiteral (j : Nat) (l : j<n) (i : Nat) (u : i<10)
    (read : 16≤select (layer i) (lane (fs j))) :
    let x := -10546-12540*(11*(j:Int)+i)
    finite fs s a b n x=s j ∧ patch fs s a b n x=s j := by
  let h := 11*j+i
  have e : stop (fast fs s) (11*n) h=(select (layer i) (lane (fs j)),s j) := by
    rw [stop,if_pos (by unfold h;omega),show h=11*j+i by rfl,
      atSlot fs s j i (by omega),code,if_neg (by omega)]
  have v := Branch.literal (stop (fast fs s) (11*n)) a b (fun _ => false) h
    (by rw [e];exact read)
  rw [e] at v
  dsimp only
  rw [patch,if_pos (by omega)]
  have q : finite fs s a b n (-10546-12540*(11*(j:Int)+i))=s j :=
    Eq.trans (congrArg _ (by unfold h;omega)) v
  exact ⟨q,q⟩

theorem finiteHits (t : Nat) (accept : Pair → Bool) :
    test accept (view (finite fs s a b n) t)=true ↔
      ∃j,j<n ∧ t=tick j ∧ accept (runState fs s a b (j+1))=true := by
  rw [finite,stopped,accepts]
  constructor
  · rintro ⟨q,i,e,h⟩
    exact ⟨i,by unfold tick at e;omega,e,h⟩
  rintro ⟨i,l,e,h⟩
  exact ⟨by unfold tick at e;omega,i,e,h⟩

theorem patchHits (t : Nat) (l : t≤7247+94380*n) (accept : Pair → Bool) :
    test accept (view (patch fs s a b n) t)=true ↔
      ∃j,j<n ∧ t=tick j ∧ accept (runState fs s a b (j+1))=true := by
  have u : Stream.Reader.Near (view (patch fs s a b n) t) (view (finite fs s a b n) t) := by
    intro i lo _
    apply light_cone
    intro k h _
    rw [patch,if_pos (by unfold Stream.Reader.path at h;omega)]
  rw [localTest u,finiteHits]

end Rule30.DrumEast.Lamp.Branch.Short
