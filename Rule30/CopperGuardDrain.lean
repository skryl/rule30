import Rule30.CopperGuardRead

/-!
A single forward pass finds an empty launch after the survivors,
with a second head exactly 1627 terminal periods farther on. This
inner pass is for append timing only. It never reports a halt.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
open Pulse (Word)
open CTS (Program)
open Queue (launch body limit)
open Queue.Echo (Trace Launch)

variable {L : Trace} {s r j e z u v : Nat} {p : Program} {b : Bool} {w : Word}

theorem pop (j : Nat) (b : Bool) (w : Word) :
    launch j (encode (b::w))+(if b then 603 else 1627)*2^j=
      launch (j+12) (encode w) := by
  change launch j (letter (some b)++encode w)+_=_
  rw [Queue.added,show limit j (letter (some b))=j+12 by cases b <;> rfl,
    Queue.formula,Queue.formula,Nat.mul_succ (2^(j+12)) (body (encode w))]
  cases b
  · rw [show body (letter (some false))=2468 by decide,
      Nat.pow_add 2 j 12,if_neg (by decide)];omega
  rw [show body (letter (some true))=3492 by decide,
    Nat.pow_add 2 j 12,if_pos rfl];omega

theorem nextLaunch (h : Launch p L s j (encode (b::w))) :
    Launch p L (position s j b) (j+12) (encode w) ∧
    Near (position s j b) (late s j) (j+12) := by
  constructor
  · have f := h.move (pop j b w)
    cases b <;> exact f
  unfold Near position early late
  have := Nat.two_pow_pos j
  rw [Nat.pow_add 2 j 12]
  cases b <;> simp <;> omega

inductive Drain (L : Trace) : Nat → Nat → Nat → Nat → Prop where
  | done {s r z} : Read L s r none s z → Drain L s r s z
  | more {s r b y t e z} : Read L s r (some b) y t →
      Drain L y t e z → Drain L s r e z

theorem Drain.unique (h : Drain L s r e z) (g : Drain L s r u v) :
    e=u ∧ z=v := by
  induction h generalizing u v with
  | done a =>
    cases g with
    | done c => exact ⟨rfl,(a.unique c).2.2⟩
    | more c _ => have := (a.unique c).1;contradiction
  | more a _ ih =>
    cases g with
    | done c => have := (a.unique c).1;contradiction
    | more c d =>
      obtain ⟨_,rfl,rfl⟩ := a.unique c
      exact ih d

theorem Drain.forward (h : Drain L s r e z) (g : s≤r) :
    s≤e ∧ e≤z ∧ r≤z := by
  induction h with
  | done a => exact ⟨Nat.le_refl _,(a.forward g).2⟩
  | more a _ ih =>
    obtain ⟨u,v,x⟩ := a.forward g
    obtain ⟨l,m,n⟩ := ih v
    exact ⟨Nat.le_trans u l,m,Nat.le_trans x n⟩

theorem drain (h : Launch p L s j (encode w)) (g : Near s r j) :
    let k := limit j (encode w)
    ∃ e, Drain L s r e (late e k) ∧ Launch p L e k [] ∧ launch j (encode w)+e=s+2^k := by
  induction w generalizing s r j with
  | nil => exact ⟨s,.done (empty h g),h,by
      change launch j []+s=s+2^j;rw [Queue.vacant,Nat.add_comm]⟩
  | cons b w ih =>
    have a := nextLaunch h
    obtain ⟨e,u,f,d⟩ := ih a.1 a.2
    have l : limit j (encode (b::w))=limit (j+12) (encode w) := by
      rw [limit,limit,size,size,List.length_cons];omega
    dsimp only
    rw [l]
    refine ⟨e,.more (packetRead h g) u,f,?_⟩
    have m := pop j b w
    unfold position early late at d
    cases b <;> simp at m d <;> omega

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
