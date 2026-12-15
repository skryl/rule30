import Rule30.CompassBellCrestLoomBase

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)

def sides (h : Nat) (g : Bool) (p : Nat×Nat) :=
  core h g true p.1++core h g false p.2
def pair (h : Nat) (p : Nat×Nat) :=
  emit (sides h false p)++S++emit (sides h true p)
def stride : Nat → Nat
  | 0 => 5
  | h+1 => 2*depth (h+1)+2

variable {m n : Nat} {p : Nat×Nat}

theorem prime (h : Nat) (g : Bool) (p : Nat×Nat) :
    (sides h g p).length=2*depth h+(bit h g p.1).toNat+(bit h g p.2).toNat := by
  rw [sides,List.length_append,coreSize,coreSize];omega

theorem both (h m : Nat) :
    (bit (h+1) false m).toNat+(bit (h+1) true m).toNat=1 := by
  rw [bit,bit];cases decide (m%2=1) <;> rfl

theorem pairSize (h : Nat) (p : Nat×Nat) : (pair h p).length=8*stride h := by
  rw [pair,List.length_append,List.length_append,emitSize,emitSize,prime,prime,
    show S.length=8 by rfl]
  cases h
  · rfl
  case succ h =>
    rw [stride]
    have := both h p.1
    have := both h p.2
    omega

theorem preserved (h : Nat) (g : Bool) (e : even p) :
    Block start start (emit (sides (h+1) g p)) (emit (sides h g (half p))) := by
  rw [sides,sides,emitJoin,emitJoin]
  have q := left h g p.1
  rw [show bit (h+1) g p.1=bit (h+1) g p.2 by rw [bit,bit];rw [show p.1%2=p.2%2 from e]] at q
  exact q.append (right h g p.2)

theorem transfer (h : Nat) (e : even p) :
    Block start start (pair (h+1) p) (pair h (half p)) := by
  have z : Block start start S S := by unfold Block;decide +kernel
  exact ((preserved h false e).append z).append (preserved h true e)

theorem fixed (p : Nat×Nat) : Block start start (pair 0 p) (pair 0 p) := by
  change Block start start (pair 0 (0,0)) (pair 0 (0,0))
  unfold Block;decide +kernel

theorem parity (u : Word) (a b : Bool) (e : (u.length+a.toNat)%2=b.toNat) :
    ∃v,Block (phase a) (phase b) (emit u) v := by
  induction u generalizing a with
  | nil =>
    have h : a=b := by cases a <;> cases b <;> first | rfl | contradiction
    subst a
    exact ⟨_,stay _⟩
  | cons c u ih =>
    have q : (u.length+(!a).toNat)%2=b.toNat := by
      rw [List.length_cons] at e
      cases a <;> simp at e ⊢ <;> omega
    obtain ⟨v,l⟩ := ih (!a) q
    exact ⟨_,(pass a c).append l⟩

theorem fires (h : Nat) (e : ¬even p) :
    Cut start (pair (h+1) p) (8*depth (h+1)+5) := by
  have z : (bit (h+1) false p.1).toNat+(bit (h+1) false p.2).toNat=1 := by
    unfold even at e
    rw [bit,bit]
    by_cases l : p.1%2=1
    · rw [decide_eq_true l,decide_eq_false (by omega)];rfl
    rw [decide_eq_false l,decide_eq_true (by omega)];rfl
  have l : (sides (h+1) false p).length=2*depth (h+1)+1 := by rw [prime];omega
  obtain ⟨v,t⟩ := parity (sides (h+1) false p) false true (by rw [l];simp)
  have a : Cut (phase true) S 1 :=
    ⟨[false],List.replicate 6 false,[],rfl,rfl,by unfold Block;decide +kernel⟩
  have k := a.prepend t
  rw [emitSize,l,show 4*(2*depth (h+1)+1)+1=8*depth (h+1)+5 by omega] at k
  exact k.append _

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
