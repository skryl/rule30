import Rule30.DoubleRelayBobbinTrackAlignPhase

/-! Only the high contacts need to be carried. Any two strictly
order-preserving deliveries with equal residues on those contacts
reach the same Trio verdict. No restriction is placed on low dates. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Align
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open Rotor.Front.Pair.Compass
open Queue (panel data launch)
open TrackOrigin (board)
open TrackTriplet (init moment samples)
open Latch (table)
open Ruler (frame)
set_option Elab.async false

variable {p : CTS.Program} {P u v w : Word} {H : Prop} {a b c i j k n : Nat}

open TrackChime (adjacent next)
open TrackTriplet (locked close lock arrival pulses)

def Marked (s : Nat → Bool) (f : Nat → Nat) (t : Nat) :=
  ∃i,s i=true ∧ f i=t

def Ordered (s : Nat → Bool) (f : Nat → Nat) :=
  ∀{i j},s i=true → s j=true → i<j → f i<f j

variable {s : Nat → Bool} {f g : Nat → Nat}

theorem reflects (h : Ordered s f) (a : s i=true) (b : s j=true) (d : f i<f j) : i<j := by
  rcases Nat.lt_trichotomy i j with t|t|t
  · exact t
  · rw [t] at d;omega
  have := h b a t
  omega

theorem next_iff (h : Ordered s f) (a : s i=true) (b : s j=true) :
    adjacent (Marked s f) (f i) (f j) ↔ TrackChime.next s i j := by
  constructor
  · rintro ⟨_,d,_,t⟩
    refine ⟨a,reflects h a b d,b,?_⟩
    intro k p q
    cases z : s k with
    | false => rfl
    | true => exact False.elim (t _ (h a z p) (h z b q) ⟨k,z,rfl⟩)
  rintro ⟨_,d,_,t⟩
  refine ⟨⟨i,a,rfl⟩,h a b d,⟨j,b,rfl⟩,?_⟩
  rintro _ p q ⟨k,z,rfl⟩
  have := t k (reflects h a z p) (reflects h z b q)
  rw [this] at z
  contradiction

theorem transfer (u : Ordered s f) (v : Ordered s g) (e : ∀i,s i=true → f i%35=g i%35)
    (p : locked (Marked s f)) : locked (Marked s g) := by
  obtain ⟨a,b,c,z,t⟩ := p
  obtain ⟨i,l,rfl⟩ := z.1.1
  obtain ⟨j,m,rfl⟩ := z.2.1
  obtain ⟨k,n,rfl⟩ := z.2.2.2.1
  refine ⟨g i,g j,g k,⟨(next_iff v l m).mpr ((next_iff u l m).mp z.1),
      (next_iff v m n).mpr ((next_iff u m n).mp z.2)⟩,?_⟩
  rw [lock,←e i l,←e j m,←e k n]
  exact t

structure Route (P w : Word) (f : Nat → Nat) : Prop where
  order : Ordered (contact P w) f
  grid : ∀i,contact P w i=true → f i%block=0
  phase : ∀i,contact P w i=true → f i%35=receipt P w i%35

theorem standard (h : Latch.Emitter P w H) : Route P w (receipt P w) :=
  ⟨fun _ _ t => order h t,fun _ _ => aligned h _,fun _ _ => rfl⟩

theorem routed (h : Latch.Emitter P w H) (z : Route P w f) :
    locked (Marked (contact P w) f) ↔ H := by
  have p : contact P w=samples P w := funext (actual h)
  have q : Ordered (contact P w) (arrival P w (TrackChime.adjust w)) :=
    fun _ _ t => TrackTriplet.growing _ _ _ t
  have e (i : Nat) (a : contact P w i=true) :
      f i%35=arrival P w (TrackChime.adjust w) i%35 := (z.phase i a).trans (phase h i)
  have r : locked (Marked (contact P w) (arrival P w (TrackChime.adjust w))) ↔ H := by
    rw [p]
    exact TrackTriplet.alignedLock h (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))
  exact Iff.trans ⟨transfer z.order q e,transfer q z.order (fun i a => (e i a).symm)⟩ r

end Rule30.DoubleRelay.Bobbin.Track.Align
