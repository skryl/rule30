import Rule30.TagRelayApexTrioPair
import Rule30.TagRelayApexRank

/-! A single pass over the sixteen inputs suffices for an arbitrary
table. If its target is already occupied the current input merges
with it. Otherwise a transposition installs the new target. As yet
unprocessed phases stay distinct from every other phase. -/
namespace Rule30.TagRelay.Apex.Trio
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open Rank (label duplicate seen rank)

def place (f : Table) : Nat → Script
  | 0 => []
  | n+1 =>
    let p := place f n
    p++slot (duplicate f n) (act p (label n)) (f (label n))

def compile (f : Table) := place f 16

private structure Valid (f : Table) (n : Nat) (p : Script) : Prop where
  set : ∀ i : Nibble, i.val<n → act p i=f i
  free : ∀ i j : Nibble, n≤i.val → act p i=act p j → i=j

private theorem cancel_swap (a b i : Nibble) :
    change false a b (change false a b i)=i := by
  by_cases e : i=a
  · subst i
    by_cases g : b=a <;> simp [change,g]
  by_cases g : i=b <;> simp [change,e,g]

private theorem cancel_at (m : Bool) (a b i j : Nibble)
    (h : m=true → i≠a ∧ i≠b) (e : change m a b i=change m a b j) : i=j := by
  cases m with
  | false =>
    exact (cancel_swap a b i).symm.trans
      ((congrArg (change false a b) e).trans (cancel_swap a b j))
  | true =>
    obtain ⟨u,v⟩ := h rfl
    by_cases g : j=a <;> simp [change,u,v,g] at e
    exact e

private theorem valid (f : Table) (n : Nat) (h : n≤16) : Valid f n (place f n) := by
  induction n with
  | zero =>
    exact ⟨fun _ a => by omega,fun _ _ _ e => e⟩
  | succ n ih =>
    have prev := ih (by omega)
    have l : (label n).val=n := Nat.mod_eq_of_lt (by omega)
    constructor
    · intro i t
      simp only [place,act_append,on_slot]
      by_cases e : i=label n
      · subst i
        rw [change,if_pos rfl]
      have u : i.val≠n := fun g => e (Fin.ext (g.trans l.symm))
      have v : act (place f n) i≠act (place f n) (label n) :=
        fun g => e (prev.free _ _ (by omega) g.symm).symm
      rw [change,if_neg v,prev.set i (by omega)]
      by_cases a : f i=f (label n)
      · rw [if_pos ((seen _ _).mpr ⟨i,by omega,a⟩)]
      rw [if_neg a,ite_self]
    · intro i j t e
      apply prev.free i j (by omega)
      simp only [place,act_append,on_slot] at e
      refine cancel_at _ _ _ _ _ ?_ e
      intro a
      obtain ⟨r,b,c⟩ := (seen _ _).mp a
      constructor
      · intro g
        have z := congrArg Fin.val (prev.free i (label n) (by omega) g)
        omega
      · intro g
        rw [←c,←prev.set _ b] at g
        have z := congrArg Fin.val (prev.free i r (by omega) g)
        omega

theorem correct (f : Table) (i : Nibble) : act (compile f) i=f i :=
  (valid f 16 (by decide)).set i i.isLt

private theorem costs (f : Table) (n : Nat) (h : n≤16) :
    (place f n).length=51*n ∧ drops (place f n)+rank f n=n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have g := ih (by omega)
    have d : duplicate f n=true → act (place f n) (label n)≠f (label n) := by
      intro t e
      obtain ⟨j,a,b⟩ := (seen _ _).mp t
      have v := valid f n (by omega)
      have l : (label n).val=n := Nat.mod_eq_of_lt (by omega)
      rw [←b,←v.set j a] at e
      have z := congrArg Fin.val (v.free (label n) j (by omega) e)
      omega
    simp only [place,List.length_append,length_slot,drops_append,drops_slot,rank]
    cases e : duplicate f n with
    | false => simp;omega
    | true => rw [if_neg (d e)];simp;omega

theorem geometry (f : Table) :
    (compile f).length=816 ∧ drops (compile f)+rank f 16=16 :=
  costs f 16 (by decide)

private def charge (c : Letter) := decide (c=.drop)

private theorem single (c : Letter) : Rank.Single (next c) (charge c) := by
  refine ⟨1,7,?_⟩
  cases c <;> decide +kernel

private theorem accounting (p : Script) (i : Nibble) :
    p.foldl (fun j c => next c j) i=act p i ∧
    (p.map (fun c => (charge c).toNat)).sum=drops p := by
  induction p generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons c p ih =>
    rw [List.foldl_cons,List.map_cons,List.sum_cons,act,drops,(ih _).1,(ih i).2]
    cases c <;> exact ⟨rfl,rfl⟩

theorem lower (p : Script) : 16≤rank (act p) 16+drops p := by
  have a := Rank.script next charge single p id
  simp only [Rank.identity,id_eq,fun i => (accounting p i).1,(accounting p 0).2] at a
  exact a

/-- No script over these three physical returns can implement the
same function with fewer uses of the singular return. -/
theorem optimal (f : Table) (p : Script) (h : ∀ i, act p i=f i) :
    drops (compile f)≤drops p := by
  have a := lower p
  rw [funext h] at a
  have b := (geometry f).2
  omega

theorem duration (f : Table) : Sequence.size ((compile f).map command)=21715392 := by
  rw [(physical _).1,(geometry _).1]

theorem send (f : Table) {x y : Row} {i : Nibble}
    (g : Ready x (Sequence.lay ((compile f).map command) y) i) :
    Ready (run x 21715392) y (f i) := by
  have a := perform (compile f) g
  rwa [correct,(geometry f).1] at a

def packet (f : Table) : Command where
  cost := 21715392
  positive := by decide
  state := f
  tape := Sequence.lay ((compile f).map command)
  send := send f
  same := by
    intro x y j a b
    exact Sequence.same _ a (by rwa [duration])

end Rule30.TagRelay.Apex.Trio
