import Rule30.CompassTridentPrime

/-!
The rear lane continues through the first empty reading. Its beat labels
are proof indices for the three-state cycle of subsequent readings.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trident

open ForwardBounce (Desk)
open ForwardLocal (now)

inductive Survey (d : Nat) : Desk → Bank → Desk → Bank → Prop
  | last {a v b w} : Read d a v none b w → Survey d a v b w
  | step {a v b w c z h} :
      Read d a v (some h) b w → Survey d b w c z → Survey d a v c z

inductive Beat (d : Nat) (a : Desk) (v : Bank) : Nat → Desk → Bank → Prop
  | first {b w} : Survey d a v b w → Beat d a v 0 b w
  | next {b c w z i k} : Beat d a v i b w → Step d b w c z k → Beat d a v (i+1) c z

def Rise (d : Nat) (a : Desk) (v : Bank) (b : Desk) (w : Bank) :=
  ∃ k, Beat d a v (3*k+2) b w

def First (d : Nat) (a : Desk) (v : Bank) (x b : Desk) (w : Bank) :=
  Rise d a v b w ∧ now d x<now d b ∧
    ∀ c z, Rise d a v c z → now d x<now d c → now d b≤now d c

variable {d i : Nat} {a b x : Desk} {s t : Trestle.Bank} {v w : Bank}

theorem Sync.survey (h : Sync s v) (f : Trestle.Survey d a s b t) :
    ∃ w, Survey d a v b w ∧ Sync t w := by
  induction f generalizing v with
  | last f =>
    obtain ⟨_,u,g⟩ := h.read f
    exact ⟨_,.last u,g⟩
  | step f _ ih =>
    obtain ⟨_,u,g⟩ := h.read f
    obtain ⟨_,k,q⟩ := ih g
    exact ⟨_,.step u k,q⟩

theorem Sync.beat (h : Sync s v) (f : Trestle.Beat d a s i b t) :
    ∃ w, Beat d a v i b w ∧ Sync t w := by
  induction f with
  | first f =>
    obtain ⟨_,u,g⟩ := h.survey f
    exact ⟨_,.first u,g⟩
  | next _ j ih =>
    obtain ⟨_,u,g⟩ := ih
    obtain ⟨_,k,q⟩ := g.step j
    exact ⟨_,.next u k,q⟩

theorem Sync.survey' (h : Sync s v) (f : Survey d a v b w) :
    ∃ t, Trestle.Survey d a s b t ∧ Sync t w := by
  induction f generalizing s with
  | last f =>
    obtain ⟨_,u,g⟩ := h.read' f
    exact ⟨_,.last u,g⟩
  | step f _ ih =>
    obtain ⟨_,u,g⟩ := h.read' f
    obtain ⟨_,k,q⟩ := ih g
    exact ⟨_,.step u k,q⟩

theorem Sync.beat' (h : Sync s v) (f : Beat d a v i b w) :
    ∃ t, Trestle.Beat d a s i b t ∧ Sync t w := by
  induction f with
  | first f =>
    obtain ⟨_,u,g⟩ := h.survey' f
    exact ⟨_,.first u,g⟩
  | next _ j ih =>
    obtain ⟨_,u,g⟩ := ih
    obtain ⟨_,k,q⟩ := g.step' j
    exact ⟨_,.next u k,q⟩

theorem Sync.rise (h : Sync s v) (f : Trestle.First d a s x b t) :
    ∃ w, First d a v x b w ∧ Sync t w := by
  obtain ⟨⟨k,f⟩,j,m⟩ := f
  obtain ⟨_,u,g⟩ := h.beat f
  refine ⟨_,⟨⟨k,u⟩,j,?_⟩,g⟩
  rintro c z ⟨n,p⟩
  obtain ⟨_,r,_⟩ := h.beat' p
  exact m c _ ⟨n,r⟩

theorem Sync.rise' (h : Sync s v) (f : First d a v x b w) :
    ∃ t, Trestle.First d a s x b t ∧ Sync t w := by
  obtain ⟨⟨k,f⟩,j,m⟩ := f
  obtain ⟨_,u,g⟩ := h.beat' f
  refine ⟨_,⟨⟨k,u⟩,j,?_⟩,g⟩
  rintro c z ⟨n,p⟩
  obtain ⟨_,r,_⟩ := h.beat p
  exact m c _ ⟨n,r⟩

end Rule30.Rotor.Front.Pair.Compass.Trident
