import Rule30.TrackGraftPrefix

/-! The order of each physical write in the next tape follows from
the source computation on the prefix ending immediately before it. -/
namespace Rule30.TrackGraft
open HiddenTile.Ivy.Fifo (Word)
open TrackBrake (fuse)
open DoubleRelay.Bobbin
set_option Elab.async false

variable {d k n m : Nat}

theorem ordered (v : List (Group d)) (l : k≤d) (e : 2^d∣n) (r : m≤(data v).length)
    (f g : Nat → Word) (h : ∀i p,(data v)[i]?=some p →
      f i=part d (n+i) k p ∧ g i=part d (n+i) (k+1) p) :
    (machine.walk true true (fuse f m)).2=fuse g m := by
  induction v generalizing n m f g with
  | nil =>
    have s : m=0 := Nat.eq_zero_of_le_zero r
    rw [s];rfl
  | cons c v ih =>
    have q : data (c::v)=c.pairs++data v := rfl
    rw [q] at h
    rw [q,List.length_append,Group.count] at r
    have front (i : Nat) (p : Pair) (w : c.pairs[i]?=some p) :
        f i=part d (n+i) k p ∧ g i=part d (n+i) (k+1) p := by
      apply h
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp w).choose,w]
    by_cases s : m≤2^d
    · rw [partial_group c s e (by omega : k≤d+1) f (fun i p z => (front i p z).1),
        partial_group c s e (by omega : k+1≤d+1) g (fun i p z => (front i p z).2)]
      exact c.sent s k
    have t := ih (n:=n+2^d) (m:=m-2^d) (Nat.dvd_add e (Nat.dvd_refl _)) (by omega)
      (fun i => f (2^d+i)) (fun i => g (2^d+i)) (by
        intro i p z
        rw [Nat.add_assoc]
        apply h
        rw [List.getElem?_append_right (by rw [Group.count];omega),Group.count,
          Nat.add_sub_cancel_left,z])
    rw [show m=2^d+(m-2^d) by omega,split,split g,
      local_part c e (by omega : k≤d+1) f (fun i p z => (front i p z).1),
      local_part c e (by omega : k+1≤d+1) g (fun i p z => (front i p z).2),
      Weave.Machine.append,one c k l]
    dsimp only
    rw [t]

def symbol (d k : Nat) (w : Data) (i : Nat) :=
  part d i k (w[i]?.getD (false,false))
def prior (d k : Nat) (w : Data) (i : Nat) := fuse (symbol d k w) i

theorem delivered (v : List (Group d)) (l : k≤d) (r : m≤(data v).length) :
    (machine.walk true true (prior d k (data v) m)).2=prior d (k+1) (data v) m := by
  apply ordered v l (Nat.dvd_zero _) r
  intro i p h
  simp [symbol,h]

theorem route (v : List (Group d)) (l : k≤d) {p : Pair} (r : (data v)[m]?=some p) :
    let s := machine.walk true true (prior d k (data v) m)
    (machine.walk true s.1 (part d m k p)).2=part d m (k+1) p := by
  have a := (List.getElem?_eq_some_iff.mp r).choose
  have f := delivered v l (m:=m+1) a
  have g := delivered v l (m:=m) (by omega)
  rw [prior,fuse,prior,fuse,symbol,symbol,r,Option.getD_some,Weave.Machine.append] at f
  dsimp only at f
  rw [show (machine.walk true true (fuse (symbol d k (data v)) m)).2=
      fuse (symbol d (k+1) (data v)) m from g] at f
  exact List.append_cancel_left f

theorem parity (u : Word) :
    (machine.walk true true u).1=decide (u.length%2=0) := by
  exact congrArg Prod.fst (Track.substitute payload u)

theorem initial_count (d : Nat) (w : Data) (m : Nat) : (prior d 0 w m).length=2*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prior,fuse,List.length_append,←prior,ih,symbol,part,if_pos rfl,Nat.mul_succ]
    rfl

theorem active_phase (v : List (Group d)) (l : k≤d) {p : Pair}
    (r : (data v)[m]?=some p) (q : p.2=true) :
    (prior d k (data v) m).length%2=0 := by
  by_cases t : k=0
  · rw [t,initial_count];omega
  have a := route v l r
  dsimp only at a
  rw [parity,part,part,q,if_neg (by omega : ¬k+1=0)] at a
  by_cases h : (prior d k (data v) m).length%2=0
  · exact h
  rw [decide_eq_false h] at a
  rw [if_neg t,if_pos rfl,if_pos rfl] at a
  exact False.elim ((by decide +kernel : (machine.walk true false [false,true]).2≠[false,true]) a)

end Rule30.TrackGraft
