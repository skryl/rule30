import Rule30.TrackChimeTrioMatch
import Rule30.TrackChimeRoute

/-! Unbounded equivalence of the physical rolling alarm and recognition
of three consecutive highs at phases 26, 23, 26. -/
namespace Rule30.TrackChime.Trio
open Beat (kind Routed)
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

def trace (u : Nat → Bool) (d t : Nat) := ∃i,u i=true ∧ date d i=t

variable {x : Row} {u : Nat → Bool} {d n a b c k : Nat}

theorem mark (u : Nat → Bool) (d i : Nat) : trace u d (date d i) ↔ u i=true := by
  constructor
  · rintro ⟨j,v,e⟩
    unfold date at e
    rwa [show i=j by omega]
  exact fun h => ⟨_,h,rfl⟩

theorem edge (u : Nat → Bool) (d a b : Nat) :
    adjacent (trace u d) (date d a) (date d b) ↔
    u a=true ∧ a<b ∧ u b=true ∧ ∀j,a<j → j<b → u j=false := by
  rw [adjacent,mark,mark]
  unfold date
  constructor
  · rintro ⟨p,l,q,r⟩
    refine ⟨p,by omega,q,?_⟩
    intro j v w
    cases e : u j with
    | false => rfl
    | true => exact False.elim (r (d+2097152*j) (by omega) (by omega) ⟨j,e,rfl⟩)
  rintro ⟨p,l,q,r⟩
  refine ⟨p,by omega,q,?_⟩
  rintro t v w ⟨j,e,g⟩
  unfold date at g
  rw [r j (by omega) (by omega)] at e
  contradiction

def locked (u : Nat → Prop) :=
  ∃a b c,adjacent u a b ∧ adjacent u b c ∧ a%35=26 ∧ b%35=23 ∧ c%35=26

theorem phases (d a b c : Nat) :
    (date d a%35=26 ∧ date d b%35=23 ∧ date d c%35=26) ↔
    rise d a ∧ fall d b ∧ rise d c := by
  have t (n : Nat) : (kind n=1 ↔ n%35=26) ∧ (kind n=3 ↔ n%35=23) := by
    have h : ∀r : Fin 35,(kind r.val=1 ↔ r.val=26) ∧ (kind r.val=3 ↔ r.val=23) :=
      by decide +kernel
    simpa only [kind,Nat.mod_mod] using h ⟨n%35,by omega⟩
  simp only [rise,fall,(t _).1,(t _).2]

theorem sounded (g : done u d n) : locked (trace u d) := by
  obtain ⟨c,_,q,r,b,m,s,⟨w,y⟩,j⟩ := g
  obtain ⟨a,f,t,v,i⟩ := y
  refine ⟨date d a,date d b,date d c,?_,?_,(phases ..).mpr ⟨v,w,r⟩⟩
  · exact (edge ..).mpr ⟨t,f,s,i⟩
  exact (edge ..).mpr ⟨s,m,q,j⟩

theorem recognized (u : Nat → Bool) (d : Nat) :
    (∃n,scan u d n=3) ↔ locked (trace u d) := by
  constructor
  · rintro ⟨n,p⟩
    exact sounded ((finish ..).mp p)
  rintro ⟨i,j,l,g,f,p⟩
  obtain ⟨a,_,rfl⟩ := g.1
  obtain ⟨b,_,rfl⟩ := f.1
  obtain ⟨c,_,rfl⟩ := f.2.2.1
  obtain ⟨ha,ab,hb,h₁⟩ := (edge ..).mp g
  obtain ⟨_,bc,hc,h₂⟩ := (edge ..).mp f
  obtain ⟨x,y,z⟩ := (phases ..).mp p
  have h : one u d b := ⟨a,ab,ha,x,h₁⟩
  have v : two u d c := ⟨b,bc,hb,⟨y,h⟩,h₂⟩
  exact ⟨c+1,(finish ..).mpr ⟨c,by omega,hc,z,v⟩⟩

theorem transport {p q : Nat → Prop} {f : Nat → Nat} (g : Routed p q f) :
    locked q ↔ locked p := by
  have z {i j k : Nat} (a : p i) (b : p j) (c : p k) :
      (adjacent q (f i) (f j) ∧ adjacent q (f j) (f k) ∧
        f i%35=26 ∧ f j%35=23 ∧ f k%35=26) ↔
      (adjacent p i j ∧ adjacent p j k ∧ i%35=26 ∧ j%35=23 ∧ k%35=26) := by
    rw [Beat.routedEdge g a b,Beat.routedEdge g b c,g.phase a,g.phase b,g.phase c]
  constructor
  · rintro ⟨i,j,k,h,r,v⟩
    obtain ⟨_,a,rfl⟩ := (g.exactly i).mp h.1
    obtain ⟨_,b,rfl⟩ := (g.exactly j).mp r.1
    obtain ⟨_,c,rfl⟩ := (g.exactly k).mp r.2.2.1
    exact ⟨_,_,_,(z a b c).mp ⟨h,r,v⟩⟩
  rintro ⟨i,j,k,h,r,v⟩
  exact ⟨_,_,_,(z h.1 r.1 r.2.2.1).mpr ⟨h,r,v⟩⟩

theorem alarm (g : Armed x d) (p : agrees x d u) (dense : Bool) :
    (∃t,test count dense x t) ↔ locked (trace u d) :=
  (report g p _).trans (recognized ..)

theorem actualAlarm (g : Armed x d) (dense : Bool) :
    (∃t,test count dense x t) ↔ locked (trace (selected x d) d) :=
  alarm g (truthful x d) _

theorem forever (g : Armed x d) (p : agrees x d u) (dense : Bool) :
    (∃j,∀m,j≤m → test count dense x (1048576*m+15163)) ↔ locked (trace u d) := by
  constructor
  · rintro ⟨j,h⟩
    exact (alarm g p dense).mp ⟨_,h j (Nat.le_refl _)⟩
  intro h
  obtain ⟨n,e⟩ := (recognized ..).mpr h
  exact ⟨2*n,fun _ l => retry g p e l _⟩

end Rule30.TrackChime.Trio
