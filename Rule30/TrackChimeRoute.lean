import Rule30.TrackChimeAlarm
import Rule30.TrackChimeHalt

/-! A physical emitter may vary the travel time. It need only preserve
order and phase and supply one pulse per high with none inserted. -/
namespace Rule30.TrackChime.Beat
open TagRelay.Apex.Beacon.Long (test count)
open DoubleRelay.Bobbin.Track DoubleRelay.Bobbin ForwardLoom.Spur
set_option Elab.async false
set_option maxHeartbeats 1400000

structure Routed (p q : Nat → Prop) (f : Nat → Nat) : Prop where
  ordered : ∀{a b},p a → p b → a<b → f a<f b
  phase : ∀{a},p a → f a%35=a%35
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

theorem transport (g : Routed p q f) : locked q ↔ locked p := by
  have z {i j k m : Nat} (a : p i) (b : p j) (c : p k) (d : p m) :
      (fourPulses q (f i) (f j) (f k) (f m) ∧ lock (f i) (f j) (f k) (f m)) ↔
      (fourPulses p i j k m ∧ lock i j k m) := by
    rw [fourPulses,fourPulses,lock,lock,routedEdge g a b,routedEdge g b c,routedEdge g c d,
      g.phase a,g.phase b,g.phase c,g.phase d]
  constructor
  · rintro ⟨i,j,k,m,h,r⟩
    obtain ⟨_,a,rfl⟩ := (g.exactly i).mp h.1.1
    obtain ⟨_,b,rfl⟩ := (g.exactly j).mp h.2.1.1
    obtain ⟨_,c,rfl⟩ := (g.exactly k).mp h.2.2.1
    obtain ⟨_,d,rfl⟩ := (g.exactly m).mp h.2.2.2.2.1
    exact ⟨_,_,_,_,(z a b c d).mp ⟨h,r⟩⟩
  rintro ⟨i,j,k,m,h,r⟩
  exact ⟨_,_,_,_,(z h.1.1 h.2.1.1 h.2.2.1 h.2.2.2.2.1).mpr ⟨h,r⟩⟩

variable {n : Nat} (program : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def source (program : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :=
  wire program s (delay (Fixed.input program s))

/-- The receiver uses zero phase offset for every program and input. -/
theorem conditional {x : Row} {u : Nat → Bool} (g : Armed x 0) (b : agrees x 0 u)
    (h : Routed (source program s) (trace u 0) f) (dense : Bool) :
    (∃t,test count dense x t) ↔ Halts (Two.step program) (Two.stopped program) s :=
  (alarm g b _).trans ((transport h).trans (fixedPhase program s))

theorem persistent {x : Row} {u : Nat → Bool} (g : Armed x 0) (b : agrees x 0 u)
    (h : Routed (source program s) (trace u 0) f) (dense : Bool) :
    (∃j,∀m,j≤m → test count dense x (1048576*m+15163)) ↔
    Halts (Two.step program) (Two.stopped program) s :=
  (forever g b _).trans ((transport h).trans (fixedPhase program s))

end Rule30.TrackChime.Beat
