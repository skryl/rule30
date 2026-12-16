import Rule30.DoubleRelayBobbinTrackSevenWheelAlarm

/-! The physical listener only needs an ordered image of the high dates. A link may use a different number of whole rounds for each pulse. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

def trace (u : Nat → Bool) (t : Nat) := ∃n,u n=true ∧ date n=t

structure Routed (p q : Nat → Prop) (f : Nat → Nat) : Prop where
  ordered : ∀{a b},p a → p b → a<b → f a<f b
  phase : ∀{a},p a → f a%7=a%7
  exactly : ∀t,q t ↔ ∃a,p a ∧ f a=t

variable {p q : Nat → Prop} {f : Nat → Nat} {a b : Nat}

theorem reflects (g : Routed p q f) (l : p a) (r : p b) (e : f a<f b) : a<b := by
  rcases Nat.lt_trichotomy a b with h|rfl|h
  · exact h
  · omega
  have := g.ordered r l h
  omega

theorem routedEdge (g : Routed p q f) (l : p a) (r : p b) :
    adjacent q (f a) (f b) ↔ adjacent p a b := by
  constructor
  · rintro ⟨_,e,_,w⟩
    exact ⟨l,reflects g l r e,r,fun t i j h => w _ (g.ordered l h i) (g.ordered h r j)
      ((g.exactly _).mpr ⟨_,h,rfl⟩)⟩
  rintro ⟨_,e,_,w⟩
  refine ⟨(g.exactly _).mpr ⟨_,l,rfl⟩,g.ordered l r e,(g.exactly _).mpr ⟨_,r,rfl⟩,?_⟩
  intro t i j h
  obtain ⟨k,v,rfl⟩ := (g.exactly t).mp h
  exact w _ (reflects g l v i) (reflects g v r j) v


def Gridded (q : Nat → Prop) := ∀t,q t → t%1048576=0

def Supplies (x : Row) (q : Nat → Prop) :=
  ∀n,enable x n=true → (data x n=true ↔ q (date n))

theorem receive {x : Row} (g : Gridded q) (e : Supplies x q) :
    ∃u,agrees x u ∧ trace u=q := by
  classical
  let u (n : Nat) := decide (q (date n))
  refine ⟨u,fun n h => Bool.eq_iff_iff.mpr ((e n h).trans decide_eq_true_iff.symm),?_⟩
  funext t
  apply propext
  constructor
  · rintro ⟨n,r,rfl⟩
    exact of_decide_eq_true r
  intro r
  have z := g t r
  have h : date (t/1048576)=t := by unfold date;omega
  exact ⟨_,decide_eq_true (h.symm ▸ r),h⟩

def sent (p : Nat → Prop) (f : Nat → Nat) (t : Nat) := ∃a,p a ∧ f a=t

/-- Ordered, phase-preserving delivery at whole turns. No assumption
that all time stamps are increased by the same amount. -/
structure Link (p : Nat → Prop) (f : Nat → Nat) : Prop where
  ordered : ∀{a b},p a → p b → a<b → f a<f b
  same : ∀t,p t → f t%7=t%7
  whole : ∀t,p t → f t%1048576=0

theorem Link.route (h : Link p f) : Routed p (sent p f) f :=
  ⟨h.ordered,h.same _,fun _ => Iff.rfl⟩

theorem Link.grid (h : Link p f) : Gridded (sent p f) := by
  rintro _ ⟨i,a,rfl⟩
  exact h.whole i a

end Rule30.TrackChime.Seven.Wheel
