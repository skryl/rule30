import Rule30.DoubleRelayBobbinTrackSevenMatch
import Rule30.DoubleRelayBobbinTrackLatchSpanSignal

/-! Unbounded equivalence of the physical rolling alarm and recognition
of three consecutive highs at phase five modulo seven. -/
namespace Rule30.TrackChime.Seven
open DoubleRelay.Bobbin.Track.Latch
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

def trace (u : Nat → Bool) (t : Nat) := ∃i,u i=true ∧ date i=t

variable {x : Row} {u : Nat → Bool} {n : Nat}

theorem mark (u : Nat → Bool) (i : Nat) : trace u (date i) ↔ u i=true := by
  constructor
  · rintro ⟨j,v,e⟩
    unfold date at e
    rwa [show i=j by omega]
  exact fun h => ⟨_,h,rfl⟩

theorem edge (u : Nat → Bool) (a b : Nat) :
    adjacent (trace u) (date a) (date b) ↔
    u a=true ∧ a<b ∧ u b=true ∧ ∀j,a<j → j<b → u j=false := by
  rw [adjacent,mark,mark]
  unfold date
  constructor
  · rintro ⟨p,l,q,r⟩
    refine ⟨p,by omega,q,?_⟩
    intro j v w
    cases e : u j with
    | false => rfl
    | true => exact False.elim (r (4194304*j) (by omega) (by omega) ⟨j,e,rfl⟩)
  rintro ⟨p,l,q,r⟩
  refine ⟨p,by omega,q,?_⟩
  rintro t v w ⟨j,e,g⟩
  unfold date at g
  rw [r j (by omega) (by omega)] at e
  contradiction

theorem phases (a b c : Nat) :
    (date a%7=5 ∧ date b%7=5 ∧ date c%7=5) ↔
    rise a ∧ rise b ∧ rise c := by simp only [rise,active,decide_eq_true_eq]

theorem sounded (g : done u n) : Span.locked (trace u) := by
  obtain ⟨c,_,q,r,b,m,s,⟨w,y⟩,j⟩ := g
  obtain ⟨a,f,t,v,i⟩ := y
  refine ⟨date a,date b,date c,⟨?_,?_⟩,(phases ..).mpr ⟨v,w,r⟩⟩
  · exact (edge ..).mpr ⟨t,f,s,i⟩
  exact (edge ..).mpr ⟨s,m,q,j⟩

theorem recognized (u : Nat → Bool) :
    (∃n,scan u n=3) ↔ Span.locked (trace u) := by
  constructor
  · rintro ⟨n,p⟩
    exact sounded ((finish ..).mp p)
  rintro ⟨i,j,l,⟨g,f⟩,p⟩
  obtain ⟨a,_,rfl⟩ := g.1
  obtain ⟨b,_,rfl⟩ := f.1
  obtain ⟨c,_,rfl⟩ := f.2.2.1
  obtain ⟨ha,ab,hb,h₁⟩ := (edge ..).mp g
  obtain ⟨_,bc,hc,h₂⟩ := (edge ..).mp f
  obtain ⟨x,y,z⟩ := (phases ..).mp p
  have h : one u b := ⟨a,ab,ha,x,h₁⟩
  have v : two u c := ⟨b,bc,hb,⟨y,h⟩,h₂⟩
  exact ⟨c+1,(finish ..).mpr ⟨c,by omega,hc,z,v⟩⟩

theorem alarm (g : Armed x) (p : agrees x u) (dense : Bool) :
    (∃t,test count dense x t) ↔ Span.locked (trace u) :=
  (report g p _).trans (recognized ..)

theorem actualAlarm (g : Armed x) (dense : Bool) :
    (∃t,test count dense x t) ↔ Span.locked (trace (selected x)) :=
  alarm g (truthful x) _

theorem forever (g : Armed x) (p : agrees x u) (dense : Bool) :
    (∃j,∀m,j≤m → test count dense x (1048576*m+15163)) ↔ Span.locked (trace u) := by
  constructor
  · rintro ⟨j,h⟩
    exact (alarm g p dense).mp ⟨_,h j (Nat.le_refl _)⟩
  intro h
  obtain ⟨n,e⟩ := (recognized ..).mpr h
  exact ⟨4*n,fun _ l => retry g p e l _⟩

end Rule30.TrackChime.Seven
