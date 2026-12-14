import Rule30.QuickLibraryRankStartGate

/-!
The ordinary upper half-row re-arms the same entrance on every round.
Both inputs reverse. Unequal inputs always refuse passage. Equal
inputs alternate between refusal and permission.
-/
namespace Rule30.Quick.Seven.Library.Rank.Start
open Braid Seal

def cycle (x : Row) (m : Nat) := moving x (1152*m)

def status (a : Bool) (m : Nat) := if m%2=0 then a else !a

def admissionBit (x : Row) (m : Nat) := moving x (1152*m+759) 1

variable {x : Row} {c d : Bool}

theorem status_next (a : Bool) (m : Nat) : status a (m+1)=(!status a m) := by
  unfold status
  split <;> split <;> simp_all <;> omega

theorem following (x : Row) (m : Nat) : cycle x (m+1)=moving (cycle x m) 1152 := by
  rw [cycle,cycle,Nat.mul_succ,moving_add]

theorem Ready.live (g : Ready x c d) (m : Nat) : Ready (cycle x m) (status c m) (status d m) := by
  induction m with
  | zero => simpa [cycle,status]
  | succ m ih =>
    rw [following,status_next,status_next]
    exact ih.again

theorem Ready.outputs (g : Ready x c d) (m : Nat) :
    admissionBit x m=(status c m && status d m) ∧ moving x (1152*m+760) 1=(c ^^ d) := by
  have q := (g.live m).half_adder
  have same : (status c m ^^ status d m)=(c ^^ d) := by
    unfold status
    split <;> cases c <;> cases d <;> rfl
  rw [same] at q
  rw [admissionBit,moving_add,moving_add]
  exact q

theorem Ready.nor (g : Ready x c d) (m : Nat) :
    let u := moving x (1152*m+142) 3
    let v := moving x (1152*m+718) 2
    Pair (moving x (1152*m+758)) 4 false u v ∧
    admissionBit x m=(!(u || v)) ∧
    cycle x (m+1) 3=u ∧ cycle x (m+1) 2=v ∧ cycle x (m+1) 1=v := by
  have a := g.live m
  dsimp only
  rw [moving_add,moving_add,moving_add]
  refine ⟨a.pair.1,?_⟩
  change admissionBit x m=(!(moving (cycle x m) 142 3 || moving (cycle x m) 718 2)) ∧
    cycle x (m+1) 3=moving (cycle x m) 142 3 ∧ cycle x (m+1) 2=moving (cycle x m) 718 2 ∧
    cycle x (m+1) 1=moving (cycle x m) 718 2
  rw [a.results.1,a.results.2,(g.outputs m).1,following]
  exact ⟨by simp,a.again.input⟩

theorem Ready.opens (g : Ready x c d) (m : Nat) :
    admissionBit x m=true ↔ Upper 0 (cycle x (m+1)) base := by
  have a := g.nor m
  have h := (g.live (m+1)).high
  have z := original.input
  dsimp only at a
  rw [a.2.1]
  have test (l r : Bool) : (!(l || r))=true ↔ l=false ∧ r=false := by decide +revert
  rw [test]
  constructor
  · intro f i hi
    by_cases k : i>3
    · exact h _ k
    rcases show i=1 ∨ i=2 ∨ i=3 by omega with t|t|t <;> subst i
    · rw [a.2.2.2.2,z.2.2,f.2]
    · rw [a.2.2.2.1,z.2.1,f.2]
    rw [a.2.2.1,z.1,f.1]
  intro f
  rw [←a.2.2.1,←a.2.2.2.1,f 3 (by decide),f 2 (by decide),z.1,z.2.1]
  trivial

theorem Ready.refuses (g : Ready x c d) (m : Nat) (a : admissionBit x m=false) :
    Rightmost base (cycle x (m+1)) 3 ∨ Rightmost base (cycle x (m+1)) 2 := by
  have f := g.nor m
  dsimp only at f
  rw [f.2.1] at a
  have h := (g.live (m+1)).high
  by_cases e : cycle x (m+1) 3=false
  · right
    have d : cycle x (m+1) 2=true := by
      rw [f.2.2.1] at e
      rw [e] at a
      simpa [f.2.2.2.1] using a
    have eq : Upper (3-1) (cycle x (m+1)) base := lower h (e.trans original.input.1.symm)
    exact ⟨by rw [d,original.input.2.1]; decide,fun k hk => (eq k hk).symm⟩
  exact Or.inl ⟨by rw [original.input.1]; exact Ne.symm e,fun i hi => (h _ hi).symm⟩

theorem Ready.silent (g : Ready x c d) (diff : c≠d) (m : Nat) : admissionBit x m=false := by
  rw [(g.outputs m).1]
  unfold status
  split <;> cases c <;> cases d <;> simp_all

theorem ticket (m : Nat) : admissionBit base m=decide (m%2=1) := by
  rw [(original.outputs m).1]
  unfold status
  split
  · rw [decide_eq_false (by omega)]; rfl
  rw [decide_eq_true (by omega)]; rfl

end Rule30.Quick.Seven.Library.Rank.Start
