import Rule30.TrackChimeMatch
import Rule30.TrackChimeWire

/-! Unbounded equivalence of the physical rolling alarm and recognition
of four consecutive highs in the absolute phases 26 or 6, 23, 26, 23. -/
namespace Rule30.TrackChime.Beat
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
    | true => exact False.elim (r (d+4194304*j) (by omega) (by omega) ⟨j,e,rfl⟩)
  rintro ⟨p,l,q,r⟩
  refine ⟨p,by omega,q,?_⟩
  rintro t v w ⟨j,e,g⟩
  unfold date at g
  rw [r j (by omega) (by omega)] at e
  contradiction

theorem phases (d a b c k : Nat) :
    lock (date d a) (date d b) (date d c) (date d k) ↔
    beginAt d a ∧ endAt d b ∧ riseAt d c ∧ endAt d k := by
  have t (n : Nat) : (kind n=1 ↔ n%35=26) ∧ (kind n=2 ↔ n%35=6) ∧
      (kind n=3 ↔ n%35=23) := by
    have h : ∀r : Fin 35,(kind r.val=1 ↔ r.val=26) ∧ (kind r.val=2 ↔ r.val=6) ∧
        (kind r.val=3 ↔ r.val=23) := by decide +kernel
    simpa only [kind,Nat.mod_mod] using h ⟨n%35,by omega⟩
  simp only [lock,beginAt,endAt,riseAt,(t _).1,(t _).2.1,(t _).2.2]

theorem sounded (g : done u d n) : locked (trace u d) := by
  obtain ⟨k,_,p,z,c,l,q,⟨r,v⟩,h⟩ := g
  obtain ⟨b,m,s,⟨w,y⟩,j⟩ := v
  obtain ⟨a,f,t,u',i⟩ := y
  refine ⟨date d a,date d b,date d c,date d k,?_,(phases ..).mpr ⟨u',w,r,z⟩⟩
  rw [fourPulses,edge,edge,edge]
  exact ⟨⟨t,f,s,i⟩,⟨s,m,q,j⟩,q,l,p,h⟩

theorem recognized (u : Nat → Bool) (d : Nat) :
    (∃n,scan u d n=4) ↔ locked (trace u d) := by
  constructor
  · rintro ⟨n,p⟩
    exact sounded ((finish ..).mp p)
  rintro ⟨i,j,l,m,g,p⟩
  obtain ⟨a,_,rfl⟩ := g.1.1
  obtain ⟨b,_,rfl⟩ := g.2.1.1
  obtain ⟨c,_,rfl⟩ := g.2.2.1
  obtain ⟨k,_,rfl⟩ := g.2.2.2.2.1
  rw [fourPulses,edge,edge,edge] at g
  obtain ⟨⟨ha,ab,hb,h₁⟩,⟨_,bc,hc,h₂⟩,_,ck,hk,h₃⟩ := g
  obtain ⟨x,y,z,w⟩ := (phases ..).mp p
  have h : one u d b := ⟨a,ab,ha,x,h₁⟩
  have v : two u d c := ⟨b,bc,hb,⟨y,h⟩,h₂⟩
  have t : three u d k := ⟨c,ck,hc,⟨z,v⟩,h₃⟩
  exact ⟨k+1,(finish ..).mpr ⟨k,by omega,hk,w,t⟩⟩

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
  exact ⟨4*n,fun _ l => retry g p e l _⟩

end Rule30.TrackChime.Beat
