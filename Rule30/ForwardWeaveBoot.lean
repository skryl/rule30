import Rule30.ForwardWeaveData

/-!
The Queue input is padded with a unary length and a delimiter.
The leading zero operates the initial broad field. Every remaining
length bit divides by 64. The resulting slot size is precisely
the age of the first higher pure-power contact.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)

open Queue (code)

def pack (w : Word) : Word := false :: (List.replicate w.length false ++ true::w)

def encoding (p : Program) : Encoding :=
  { code p with start := fun w => (code p).start (pack w),
                data := fun w => (code p).data (pack w) }

theorem packed (p : Program) (w : Word) : (encoding p).row w=(code p).row (pack w) := rfl

variable {p : Program} {w v : Word} {c : Post p w} {x : Nat → Bool} {n l k : Nat}
  {r z : Port p w}

inductive Prep : Post p w → (Nat → Bool) → Nat → Port p w → Prop
  | mark {c d x y l r} :
    c.Send d (some true) (seed x) y → Load d none y l r → Prep c x l r
  | zero {c d x y l r} :
    c.Send d (some false) (divide x) y → Prep d y l r → Prep c x l r

def Boot (l : Nat) (r : Port p w) :=
  ∃ c d x, c.time 0=1 ∧ Post.Send c d (some false) source x ∧ Prep d x l r

theorem Prep.unique (a : Prep c x l r) (b : Prep c x k z) : l=k ∧ r=z := by
  induction a with
  | mark a e =>
    cases b with
    | mark b f =>
      obtain ⟨rfl,_,rfl⟩ := a.unique b
      exact e.unique f
    | zero b _ => cases a.choice.symm.trans b.choice
  | zero a _ ih =>
    cases b with
    | mark b _ => cases a.choice.symm.trans b.choice
    | zero b f =>
      obtain ⟨rfl,_,rfl⟩ := a.unique b
      exact ih f

theorem Boot.unique (a : Boot l r) (b : Boot k z) : l=k ∧ r=z := by
  obtain ⟨c,_,_,m,h,g⟩ := a
  obtain ⟨d,_,_,n,v,u⟩ := b
  obtain rfl := c.same (m.trans n.symm)
  obtain ⟨rfl,_,rfl⟩ := h.unique v
  exact g.unique u

theorem prepared (h : c.Open n (List.replicate k false ++ true::v)) (a : v.length+1=n+k)
    (e : ∀ i, x i=broad (2^(6*n+4)) (c.time i)) :
    ∃ l r, Prep c x l r ∧ Ready l r v := by
  induction k generalizing c n x with
  | zero =>
    change c.Open n (true::v) at h
    obtain ⟨d,y,f⟩ := c.transmit (seed x)
    rw [h.bit] at f
    have z := f.link.inherit _ (initiated e)
    rw [show 6*n+4=3*(n+1+v.length)+4 by omega] at z
    obtain ⟨l,r,m,t⟩ := loaded (h.pop f) none z
    exact ⟨l,r,.mark f m,t⟩
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append] at h
    obtain ⟨d,y,f⟩ := c.transmit (divide x)
    rw [h.bit] at f
    have g := h.earlyEnough (k:=6*n+4) (by omega)
    have z := f.link.inherit _ (divided g e)
    have u : 2^(6*n+4)*64=2^(6*(n+1)+4) := by
      rw [show 6*(n+1)+4=6*n+4+6 by omega,Nat.pow_add 2 (6*n+4) 6]
    rw [u] at z
    obtain ⟨l,r,m,t⟩ := ih (h.pop f) (by omega) z
    exact ⟨l,r,.zero f m,t⟩

theorem boot (p : Program) (w : Word) : ∃ l, ∃ r : Port p (pack w), Boot l r ∧ Ready l r w := by
  obtain ⟨c,u,h⟩ := Post.firstPost p (pack w)
  obtain ⟨d,y,f⟩ := c.transmit source
  unfold pack at h
  rw [h.bit] at f
  have g : c.rank=1 := h.rank
  have a := f.link.inherit _ (sourced c u g)
  obtain ⟨l,r,m,t⟩ := prepared (h.pop f) (by omega) a
  exact ⟨l,r,⟨c,d,y,u,f,m⟩,t⟩

theorem Boot.ready {r : Port p (pack w)} (h : Boot l r) : Ready l r w := by
  obtain ⟨k,z,a,v⟩ := boot p w
  obtain ⟨rfl,rfl⟩ := h.unique a
  exact v

end Rule30.ForwardWeave
