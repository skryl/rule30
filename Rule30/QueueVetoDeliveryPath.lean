import Rule30.QueueVetoDeliveryGate

/-! The upper tap transmits its actual bit through a blank interval.
The second tap retains its own bit until the pair meets. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open HiddenTile

def flight (g : Nat) := (g-2)/2
def kind (g : Nat) : Kind := ⟨min (g-2*flight g-1) 2,by omega⟩
def toe (r : Int) (g : Nat) := r-↑g
def mouth (r : Int) (g : Nat) := toe r g-↑(span (kind g))
def duration (g : Nat) := flight g+wait (kind g)

theorem geometry {g : Nat} (p : 0<g) :
    2*flight g<g ∧ gap (kind g)+2*flight g=g := by
  unfold kind gap flight
  dsimp
  omega

structure Passage (x : Row) (r : Int) (g : Nat) (a b : Bool) : Prop where
  positive : 0<g
  head : x r=a
  next : x (toe r g)=b
  blank : ∀ i, toe r g<i → i<r → x i=false
  shape : Strip (frame x (flight g)) (mouth r g) (span (kind g)) (base (kind g))

variable {x y : Row} {r : Int} {g : Nat} {a b : Bool}

theorem Passage.travel (s : Passage x r g a b) (t : Nat) (l : t≤flight g) :
    frame x t (r-2*↑t)=a ∧ frame x t (toe r g)=b ∧
    ∀i, toe r g<i → i<r-2*↑t → frame x t i=false := by
  have p := geometry s.positive
  have d : toe r g<r-2*↑t := by unfold toe;omega
  by_cases e : t=0
  · rw [e,Ruler.origin,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact ⟨s.head,s.next,s.blank⟩
  refine ⟨?_,?_,?_⟩
  · rw [frame,HeadBoundary.clear (by omega) (fun i u v => s.blank _ (by omega) (by omega)),
      Int.sub_add_cancel,s.head,s.blank _ d (by omega),Bool.false_xor]
  · rw [frame,HeadBoundary.clear (by omega) (fun i u v => s.blank _ (by omega) (by omega)),
      s.next,s.blank _ (by omega) (by omega),Bool.xor_false]
  intro i l h
  rw [frame,HeadBoundary.clear (by omega) (fun j u v => s.blank _ (by omega) (by omega)),
    s.blank i l (by omega),s.blank _ (by omega) (by omega),Bool.xor_false]

theorem Passage.meet (s : Passage x r g a b) :
    Ready (frame x (flight g)) (mouth r g) (kind g) a b := by
  have p := geometry s.positive
  have z := s.travel _ (Nat.le_refl _)
  have h : mouth r g+↑(span (kind g))=toe r g := by unfold mouth;omega
  have e : mouth r g+↑(size (kind g))=r-2*↑(flight g) := by unfold mouth toe size;omega
  exact ⟨s.shape,by rw [h];exact z.2.1,by rw [e];exact z.1,by rw [h,e];exact z.2.2⟩

theorem Passage.output (s : Passage x r g a b) :
    frame x (duration g) (mouth r g)=value a b := by
  rw [duration,Ruler.add]
  exact s.meet.output

/-- The gate consumes no cells below its output. Every lower ray
is free at the start of the approach. -/
theorem Passage.keep (s : Passage x r g a b) (e : ∀i≥mouth r g,y i=x i) :
    Passage y r g a b := by
  have d : mouth r g≤toe r g := by unfold mouth;omega
  have t : toe r g<r := by unfold toe;have := s.positive;omega
  refine ⟨s.positive,(e _ (by omega)).trans s.head,(e _ d).trans s.next,
    fun i l u => (e i (by omega)).trans (s.blank _ l u),?_⟩
  intro i l
  rw [Ruler.same e _ _ (by omega)]
  exact s.shape i l

theorem Passage.redirect (s : Passage x r g a b) {v : Bool}
    (z : y r=v) (e : ∀i<r,y i=x i) : Passage y r g v b := by
  have p := geometry s.positive
  have t : toe r g<r := by unfold toe;omega
  refine ⟨s.positive,z,(e _ t).trans s.next,fun i l u => (e i u).trans (s.blank i l u),?_⟩
  intro i l
  rw [←s.shape i l,frame,frame]
  apply light_cone
  intro j _ u
  apply e
  unfold mouth toe at u
  omega

theorem Passage.west (s : Passage x r g a b) {v : Bool}
    (z : y r=v) (e : ∀i<r,y i=x i) :
    ∀i<mouth r g,frame y (duration g) i=frame x (duration g) i := by
  have f := (s.redirect z e).meet
  have p := geometry s.positive
  have m (u : Nat) (l : u≤wait (kind g)) :
      ∀i<mouth r g,frame (frame y (flight g)) u i=frame (frame x (flight g)) u i := by
    induction u with
    | zero =>
      rw [Ruler.origin,Ruler.origin]
      intro i b
      rw [frame,frame]
      apply light_cone
      intro j _ v
      apply e
      unfold mouth toe at b
      omega
    | succ u ih =>
      intro i g'
      have w (j : Int) (h : j<mouth r g+2) :
          frame (frame y (flight g)) u j=frame (frame x (flight g)) u j := by
        by_cases c : j<mouth r g
        · exact ih (by omega) j c
        rw [show j=mouth r g+↑(j-mouth r g).toNat by omega,
          f.control u l _ (by omega),s.meet.control u l _ (by omega)]
      rw [HiddenTile.advance,HiddenTile.advance (frame x (flight g)) u,w _ (by omega),w _ (by omega),w _ (by omega)]
  rw [duration,Ruler.add,Ruler.add x]
  exact m _ (Nat.le_refl _)

end Rule30.QueueVeto.Delivery
