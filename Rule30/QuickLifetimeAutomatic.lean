import Rule30.QuickLifetimeAutomaticTable

/-!
One fully autonomous event-driven NAND. Two fixed sites contain
the complement-coded operands. The first cue carries the first
logical operand. The second cue carries NAND and belongs to the
permanent register. Both detector sites and delays are the same
as those used by the command interface.
-/
namespace Rule30.Quick.Seven.Life.Preload
open Lifetime (InBox ground)
open Decade (packed)

def initial (x : Nat) := packed (ground 23) x
def clock (d : Nat) := Lifetime.cmd (23+d)
def word (x d : Nat) := Decade.word x clock d

variable {x d : Nat} {a b : Bool}

theorem follow (e : x%65536=pattern a b) (l : d≤stop a b) :
    InBox (word x d) (cells a b d) ∧
    run (initial x) d=packed (ground (23+d)) (word x d) := by
  induction d with
  | zero => exact ⟨enter e,rfl⟩
  | succ d ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have s := Lifetime.advance p (checked (a:=a) (b:=b) (d:=d) l).1
    refine ⟨s.2,?_⟩
    rw [run,q,Lifetime.step _ s.1]
    rfl

theorem scan (e : x%65536=pattern a b) (l : d<stop a b) :
    (Cue (run (initial x) d) ↔ d=first a) ∧ (d=first a → run (initial x) d 8=a) := by
  obtain ⟨⟨i,g⟩,q⟩ := follow (d:=d) e (by omega)
  have p := (checked l).2 i
  dsimp only at p
  have r : (word x d%65536).testBit 7=(word x d).testBit 7 :=
    (Agree.truncate _ 16 7 (by decide)).symm
  rw [←g,show word x d%65536%256=word x d%256 by omega,r] at p
  rw [q,cue]
  exact p

theorem station (e : x%65536=pattern a b) :
    Node (a && b) (run (initial x) (stop a b)) := by
  obtain ⟨p,q⟩ := follow e (Nat.le_refl (stop a b))
  rw [exit] at p
  refine ⟨_,p,?_⟩
  have h : ground (23+stop a b)=ground (11+moment (a && b)) := by
    cases a <;> cases b <;> rfl
  rw [q,h]

theorem autonomous (e : x%65536=pattern a b) :
    let z := initial x
    let u := run z (first a)
    let y := run u (latency a b)
    ¬Cue z ∧ NextCue z (first a) ∧ u 8=a ∧
    NextCue u (latency a b) ∧ y 8=Quick.nand a b ∧ Port y := by
  obtain ⟨s,t,_⟩ := sizes a b
  have h := scan e t
  have q := station e
  dsimp only
  rw [←run_add]
  refine ⟨fun j => absurd ((scan e (Nat.lt_trans s t)).1.mp j) (by omega),
    ⟨s,h.1.mpr rfl,?_⟩,h.2 rfl,⟨?_,by rw [←run_add];exact (marked q).1,?_⟩,(marked q).2,_,q⟩
  · intro j _ l p
    exact absurd ((scan e (Nat.lt_trans l t)).1.mp p) (by omega)
  · have := delays a b
    omega
  intro j l u p
  rw [←run_add] at p
  have := (scan e (d:=first a+j) (by unfold stop;omega)).1.mp p
  omega

def payload (p q : Bool) (w : Nat) := pattern (!p) (!q) ||| (w <<< 16)
def seed (p q : Bool) (w : Nat) := initial (payload p q w)

theorem head (p q : Bool) (w : Nat) :
    payload p q w%65536=pattern (!p) (!q) := by
  have h : Agree (payload p q w) (pattern (!p) (!q)) 16 := by
    intro i l
    rw [payload,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬16≤i)]
    simp
  exact (Twenty.equal_mod h).trans (Nat.mod_eq_of_lt
    ((show ∀ p q : Bool, pattern (!p) (!q)<65536 by decide) p q))

theorem raw (p q : Bool) (w : Nat) (i : Int) :
    seed p q w i=if i=9 then p else if i=10 then q else seed false false w i := by
  by_cases e : i≤0
  · simp [seed,initial,packed,e,show i≠9 by omega,show i≠10 by omega]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [seed,seed,initial,initial,Decade.east,Decade.east]
  simp only [payload,pattern,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases h : j=8
  · subst j;cases p <;> cases q <;> simp <;> decide
  by_cases k : j=9
  · subst j;cases p <;> cases q <;> simp <;> decide
  have small (v : Bool) (k : Nat) (f : j≠k) : (decide (j≥k) && v.toNat.testBit (j-k))=false := by
    by_cases l : j≥k
    · have s : v.toNat<2^(j-k) := Nat.lt_of_lt_of_le (show v.toNat<2 by cases v <;> decide) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤j-k))
      rw [Nat.testBit_lt_two_pow s,Bool.and_false]
    simp [l]
  rw [if_neg (by omega),if_neg (by omega),small _ _ h,small _ _ k,small _ _ h,small _ _ k]

end Rule30.Quick.Seven.Life.Preload
