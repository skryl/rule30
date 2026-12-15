import Rule30.CompassBellCrestTempoFieldCarryPing

/-! Four single samples identify a rising joint high for any operand stream.
Two extra samples include every subsequent joint high in the Peal code. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Ping
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Lilt (pulse)

variable {m : Menu} {x : Row} {r : Nat → Row} {a : Bool} {t i j k n : Nat}

def test (r : Nat → Row) (n t : Nat) :=
  period*(n+1)≤t ∧ atSite r t=false ∧ atSite r (t-793)=false ∧
    atSite r (t-793-period*n)=true ∧ atSite r (t-period*(n+1))=true

def report (r : Nat → Row) (t : Nat) := test r 1 t ∨ test r 2 t

theorem phase (h : Choral.Loaded m 0 x) (g : test (run x) n t) :
    ∃k,n+1≤k ∧ t=pulse k := by
  obtain ⟨l,b,c,d,e⟩ := g
  obtain ⟨k,_,s,q⟩ := synced h (t:=t) (i:=n) (j:=n+1) (by unfold period at *;omega)
    ⟨by unfold period at *;omega,by rw [c,d];decide⟩ ⟨l,by rw [b,e];decide⟩
  exact ⟨k,s,q⟩

theorem joint (h : Choral.Loaded m 0 x) (p : x 0=false) (k : Nat) :
    (atSite (run x) (pulse k)=false ∧ atSite (run x) (pulse k-793)=false) ↔
      Echo.joint m k := by
  rw [reply h,input h,p,emits,Recur.state,Echo.joint]
  cases Recur.state m false k <;> cases m k <;> decide

theorem read (h : Choral.Loaded m 0 x) (p : x 0=false) (l : n+1≤k) :
    test (run x) n (pulse k) ↔
    Echo.joint m k ∧ m (k-n)=false ∧ Recur.state m false (k-n)=false := by
  have f : period*(n+1)≤pulse k := by unfold pulse period;omega
  rw [test,and_iff_right f,←and_assoc, joint h p,
    show pulse k-793-period*n=pulse (k-n)-793 by unfold pulse period;omega,
    show pulse k-period*(n+1)=pulse (k-(n+1)) by unfold pulse period;omega,
    input h,reply h,p,emits,show k-(n+1)+1=k-n by omega]
  simp

theorem sound (h : Choral.Loaded m 0 x) (p : x 0=false) (g : test (run x) n t) :
    ∃k,n+1≤k ∧ t=pulse k ∧ Echo.joint m k ∧ m (k-n)=false := by
  obtain ⟨k,l,rfl⟩ := phase h g
  obtain ⟨u,d,_⟩ := (read h p l).mp g
  exact ⟨k,l,rfl,u,d⟩

theorem one (h : Choral.Loaded m 0 x) (p : x 0=false) (l : 2≤k)
    (g : Echo.joint m k) (d : m (k-1)=false) : test (run x) 1 (pulse k) := by
  refine (read h p l).mpr ⟨g,d,?_⟩
  have a := ((Bool.and_eq_true _ _).mp g).1
  cases k with
  | zero => omega
  | succ j =>
    rw [Nat.add_sub_cancel] at d ⊢
    rw [Recur.state,d] at a
    cases e : Recur.state m false j <;> simp [e,Recur.result] at a ⊢

theorem two (h : Choral.Loaded m 0 x) (p : x 0=false) (l : 3≤k)
    (g : Echo.joint m k) (d : m (k-1)=true) (b : m (k-2)=false) :
    test (run x) 2 (pulse k) := by
  refine (read h p l).mpr ⟨g,b,?_⟩
  have a := ((Bool.and_eq_true _ _).mp g).1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
  rw [show 2+j-1=j+1 by omega] at d
  rw [show 2+j-2=j by omega] at b ⊢
  rw [show 2+j=j+1+1 by omega,Recur.state,d,Recur.state,b] at a
  cases e : Recur.state m false j <;> simp [e,Recur.result] at a ⊢

theorem receive (h : Choral.Loaded m 0 x) (p : x 0=false)
    (u : Echo.Coded m) (t : Nat) :
    report (run x) t ↔ ∃k,t=pulse k ∧ Echo.joint m k := by
  constructor
  · rintro (q|q) <;> obtain ⟨k,_,e,a,_⟩ := sound h p q <;> exact ⟨k,e,a⟩
  rintro ⟨k,rfl,g⟩
  obtain ⟨l,a⟩ := Echo.predecessor u g
  by_cases d : m (k-1)=false
  · exact Or.inl (one h p (by omega) g d)
  exact Or.inr (two h p l g (by simpa using d) (a.resolve_left (fun z => d z.2)).2)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Ping
