import Rule30.CompassSirenContact

/-!
The first stored detection occurs immediately after the first
mark. Later, head pairs reach actual launch positions arbitrarily
late. The certificates still depend on genuine Queue events.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Plan (Target)
open CTS (initial next)
open Ruler (frame)

variable (p : Target) (w : Word)

def At (m t : Nat) := Visit (target p).prog (input p w) m t

def PairAt (m t : Nat) := At p w m t ∧
  Pair (Queue.panel (target p).prog) (frame (input p w) t)

def StoredAt (m t : Nat) := At p w m t ∧
  Stored (Queue.panel (target p).prog) (frame (input p w) t)

theorem immediate (i : Nat) (h : First p (initial p.prog w) i) :
    (∃ t, StoredAt p w (4*i+1) t) ∧
      (∀ m t, At p w m t → (StoredAt p w m t ↔ 4*i<m)) := by
  have a (m t) (g : At p w m t) : StoredAt p w m t ↔ 4*i<m := by
    exact (and_iff_right g).trans
      ((stored (sound (ready p w) g).2).trans (exactFirst p w i h m))
  obtain ⟨t,j,v,n,_,_,f⟩ := actual p w i h
  exact ⟨⟨_,(a _ _ f).mpr (Nat.lt_succ_self _)⟩,a⟩

theorem fromPair (m t : Nat) (h : PairAt p w m t) :
    StoredAt p w m t := ⟨h.1,[],h.2⟩

theorem hit {m t : Nat} (h : StoredAt p w m t) :
    Halts next p.marked (initial p.prog w) := by
  obtain ⟨i,_,g⟩ := (visit p w m t h.1).mp h.2
  exact ⟨i,g⟩

theorem atHead (m : Nat) (u : Word)
    (g : (after (start p w) m).tape=false::true::true::u) :
    ∃ t≥m+1, PairAt p w (m+1) t := by
  have h : (after (start p w) (m+1)).tape=true::true::u := by
    rw [add]
    cases r : after (start p w) m with
    | mk i v =>
      rw [r] at g
      change v=false::true::true::u at g
      subst v;rfl
  have e : (after (start p w) (m+1)).tape≠[] := by rw [h];simp
  obtain ⟨t,b⟩ := complete (ready p w) e
  have d := sound (ready p w) b
  exact ⟨t,d.1,b,(pair d.2).mpr ⟨u,h⟩⟩

theorem repeated (h : Halts next p.marked (initial p.prog w)) (n : Nat) :
    ∃ m≥4*n+1, ∃ t≥m, PairAt p w m t := by
  obtain ⟨m,a,j,v,g⟩ := growth p w h n
  have d : ∃ k, 2^n=k+1 := ⟨2^n-1,by have := Nat.two_pow_pos n;omega⟩
  obtain ⟨k,e⟩ := d
  rw [e,more,List.cons_append] at g
  refine ⟨m+1,by omega,atHead p w m (false::render (train k++v)) ?_⟩
  rw [g];rfl

theorem detectsPair :
    Halts next p.marked (initial p.prog w) ↔ ∃ m t, PairAt p w m t := by
  constructor
  · intro h
    obtain ⟨m,_,t,_,g⟩ := repeated p w h 0
    exact ⟨m,t,g⟩
  rintro ⟨m,t,h⟩
  exact hit _ _ (fromPair _ _ _ _ h)

theorem detectsStored :
    Halts next p.marked (initial p.prog w) ↔ ∃ m t, StoredAt p w m t := by
  constructor
  · intro h
    obtain ⟨i,f⟩ := (earliest ..).mp h
    exact ⟨_,(immediate p w i f).1⟩
  rintro ⟨m,t,h⟩
  exact hit _ _ h

end Rule30.Rotor.Front.Pair.Compass.Siren
