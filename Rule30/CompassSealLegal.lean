import Rule30.CompassSealMatch

/-!
Exactly the legal consumed prefixes pass the comparison. Empty
configurations stay silent. Every nonempty source state has one
and only one history of its length.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Seal

open Pulse (Word)
open Plan (Target)
open Bell (emit)

def state (p : Target) (j : Nat) (w : Word) : CTS.Config p.prog := ⟨Bell.phase p j,w⟩

variable {p : Target} {w u v y z : Word} {i j n : Nat} {b : Bool}

theorem begin (p : Target) (w : Word) : CTS.initial p.prog w=state p 0 w := by
  simp [CTS.initial,state,Bell.phase]

theorem consume (p : Target) (j : Nat) (b : Bool) (w : Word) :
    CTS.next (state p j (b::w))=state p (j+1) (w++emit p j b) := by
  have q : (⟨((Bell.phase p j).val+1)%p.prog.size,Nat.mod_lt _ p.prog.positive⟩ :
      Fin p.prog.size)=Bell.phase p (j+1) := Fin.ext (Bell.rotation p j)
  cases b <;> simp [state,CTS.next,emit,q]

theorem frozen (p : Target) (j n : Nat) :
    iterateSource CTS.next (state p j []) n=state p j [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem legal (g : check p j w u v=true) :
    iterateSource CTS.next (state p j w) u.length=state p (j+u.length) v := by
  induction u generalizing j w with
  | nil =>
    rw [empty] at g
    subst w;rfl
  | cons b u ih =>
    obtain ⟨z,rfl,h⟩ := peel.mp g
    rw [List.length_cons,iterateSource,consume,ih h,show j+1+u.length=j+(u.length+1) by omega]

theorem prior (h : (iterateSource CTS.next (state p j w) n).tape≠[]) :
    ∃ u v, u.length=n ∧ check p j w u v=true ∧
      iterateSource CTS.next (state p j w) n=state p (j+n) v := by
  induction n generalizing j w with
  | zero => exact ⟨[],w,rfl,empty.mpr rfl,rfl⟩
  | succ n ih =>
    cases w with
    | nil =>
      rw [frozen] at h
      exact False.elim (h rfl)
    | cons a w =>
      rw [iterateSource,consume] at h
      obtain ⟨u,v,rfl,e,f⟩ := ih h
      exact ⟨a::u,v,rfl,peel.mpr ⟨w,rfl,e⟩,by
        rw [iterateSource,consume,f,show j+1+u.length=j+(u.length+1) by omega]⟩

theorem unique (h : check p j w u v=true) (g : check p j w y z=true)
    (l : u.length=y.length) : u=y ∧ v=z := by
  induction u generalizing w y j with
  | nil =>
    cases y with
    | nil =>
      rw [empty] at h g
      exact ⟨rfl,h.symm.trans g⟩
    | cons _ _ => contradiction
  | cons b u ih =>
    cases y with
    | nil => contradiction
    | cons c y =>
      obtain ⟨a,rfl,h1⟩ := peel.mp h
      obtain ⟨k,eq,g1⟩ := peel.mp g
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := ih h1 g1 (by simpa using l)
      exact ⟨rfl,rfl⟩

theorem extend (h : check p j w u (b::v)=true) :
    check p j w (u++[b]) (v++emit p (j+u.length) b)=true := by
  induction u generalizing w j with
  | nil =>
    rw [empty] at h
    exact peel.mpr ⟨v,h,empty.mpr rfl⟩
  | cons c u ih =>
    obtain ⟨z,rfl,g⟩ := peel.mp h
    rw [List.cons_append,List.length_cons,show j+(u.length+1)=j+1+u.length by omega]
    exact peel.mpr ⟨z,rfl,ih g⟩

theorem launch (p : Target) (w : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
    ∃ u v, check p 0 w u v=true ∧ p.marked (state p u.length v) := by
  rw [begin]
  constructor
  · rintro ⟨n,g⟩
    have b : (iterateSource CTS.next (state p 0 w) n).tape≠[] := by
      intro e
      have := g.2
      rw [e] at this
      contradiction
    obtain ⟨u,v,q,h,f⟩ := prior b
    rw [f,Nat.zero_add,←q] at g
    exact ⟨u,v,h,g⟩
  rintro ⟨u,v,h,g⟩
  exact ⟨u.length,by rw [legal h,Nat.zero_add];exact g⟩

end Rule30.Rotor.Front.Pair.Compass.Seal
