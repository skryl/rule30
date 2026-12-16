import Rule30.CyclicScanHornSirenRoles

/-! All individual compiled pops, including intermediate positions in every flag. The ordinary appendant 00001000 has eight bits even when its leading four physical data sites are low. -/
namespace Rule30.CyclicScan.HornSiren
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Siren
open Pulse (Word)
set_option Elab.async false

open Key

def send (q : Key) (b : Bool) := render (out q b)

def Matches (q : Key) (b : Bool) (k : Nat) (c : CTS.Config compiled.prog) :=
  (∃v : Word,c=Seal.state compiled k (on q b::v)) ∧
  Bell.emit compiled k (on q b)=send q b

theorem basic (j : Nat) (a : Cell) (u : Tape) (b : Bool) (p : Nat)
    (h : displays p b j a) :
    Matches (primary p j) b (4*j) (packet original j (a::u)) := by
  cases a with
  | none =>
    have e : out (primary p j) b=[] := h.2.symm
    rw [Matches,on,e]
    exact ⟨⟨_,rfl⟩,show []=render (out (primary p j) b) by rw [e];rfl⟩
  | some c =>
    have e : c=on (primary p j) b := by
      have u := h.1
      split at u
      · contradiction
      exact Option.some.inj u
    subst c
    exact ⟨⟨_,rfl⟩,(main original j _).trans (congrArg render h.2)⟩

theorem inside (j : Nat) (a : Cell) (u : Tape) (b : Bool) (p d : Nat)
    (h : displays p b j a) (l : d<4) :
    Matches (task p j d) b (4*j+d) (after (packet original j (a::u)) d) := by
  by_cases z : d=0
  · subst d
    exact basic j a u b p h
  have v : a=none ↔ b=true ∧ doubledAt p j=true := by
    rw [h.1]
    simp [Bool.and_eq_true]
  cases a with
  | none =>
    obtain ⟨rfl,e⟩ := v.mp rfl
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl
    · rw [task,if_neg (by decide),if_pos ⟨Or.inl rfl,e⟩,pulse]
      exact ⟨⟨_,rfl⟩,aux original j 1 (by decide)⟩
    · rw [task,if_neg (by decide),if_pos ⟨Or.inr rfl,e⟩,duplicate]
      exact ⟨⟨_,rfl⟩,aux original j 2 (by decide)⟩
    rw [task,if_neg (by decide),if_neg (by omega),twice]
    exact ⟨⟨_,rfl⟩,rfl⟩
  | some c =>
    have e : on (task p j d) b=false ∧ send (task p j d) b=[] := by
      rw [task,if_neg z]
      split
      · rename_i u
        have f : b=false := by
          cases b
          · rfl
          exact False.elim (by have := v.mpr ⟨rfl,u.2⟩;contradiction)
        rw [f];exact ⟨rfl,rfl⟩
      cases b <;> exact ⟨rfl,rfl⟩
    rw [Matches,e.1,e.2]
    refine ⟨?_,rfl⟩
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl
    · rw [opening];exact ⟨_,rfl⟩
    · rw [show 2=1+1 from rfl,add,opening,after,iterateSource,zero,iterateSource]
      exact ⟨_,rfl⟩
    rw [show 3=1+2 from rfl,add,opening,after,iterateSource,zero,iterateSource,zero,iterateSource]
    exact ⟨_,rfl⟩

theorem matchesAt (p : Nat) (b : Bool) (k : Nat) :
    Matches (key p k) b k (orbit p b k) := by
  obtain ⟨a,u,e,h⟩ := follows p b (k/4)
  have f := inside _ _ u b p (k%4) h (by omega)
  rw [←e,orbit,←add,Nat.div_add_mod] at f
  exact f

theorem pop (p : Nat) (b : Bool) (k : Nat) :
    ∃v : Word, (orbit p b k).tape=on (key p k) b::v ∧
      (orbit p b (k+1)).tape=v++send (key p k) b := by
  obtain ⟨⟨v,h⟩,e⟩ := matchesAt p b k
  refine ⟨v,by rw [h];rfl,?_⟩
  rw [orbit,add,←orbit,h,after,iterateSource,Seal.consume,e]
  rfl

theorem flagged (q : Key) (b : Bool) : send q b=flag ↔ q=badge ∧ b=true := by
  cases q <;> cases b <;> decide

theorem written (q : Key) (b : Bool) : Burst (send q b) ↔ send q b=flag := by
  rw [←test]
  cases q <;> cases b <;> decide

theorem enabled (q : Key) (b : Bool) : on q b=true ↔ send q b≠[] := by
  cases q <;> cases b <;> decide

end Rule30.CyclicScan.HornSiren
