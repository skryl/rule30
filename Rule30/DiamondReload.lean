import Rule30.DiamondOrbit

/-!
Change a record before the run. At the time it is reached, precisely
the two requested cells change. At the first write tick this is still
true of the entire infinite row, even for a record arbitrarily far
from the initial controller.
-/
namespace Rule30.Diamond
open Packet Cert
open Forward (put)

theorem retained (p : Program) (c : Bool) (k l i : Nat) (hi : i<436) :
    run (seed p c) (clock k) (index k+ray l-436+i)=
      if i=347 then (p (l+k)).1 else if i=435 then (p (l+k)).2 else stock.testBit i := by
  have h : Has (run (seed p c) (clock k)) (index k+ray l-436) 436 (packet (p (l+k))) := by
    rw [show index k+ray l-436=reader.start (index k) l by
      change index k+-436*↑l-436=index k-436*(↑l+1);omega]
    exact (orbit p c k).tape l
  rw [← h i hi,(literal c (p (l+k)) i).2]

theorem eval_eq {p q : Program} {k : Nat} (c : Bool)
    (e : ∀ i<k,p i=q i) : eval p c k=eval q c k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [eval,eval,e _ (by omega),ih (fun i h => e i (by omega))]

def entry (p : Program) (c : Bool) (k : Nat) := run (seed p c) (clock k)

theorem at_entry (p : Program) (c : Bool) (k : Nat) (a b : Bool) :
    entry (alter p k (a,b)) c k=write (entry p c k) (index k) a b := by
  funext j
  unfold entry
  by_cases pos : index k≤j
  · rw [write,put,if_neg (by omega),put,if_neg (by omega)]
    apply light_cone
    intro i lo _
    exact earlier (k:=k) c (by intro m h;simp [alter,show m≠k by omega]) i
      (by rw [position] at pos;omega)
  obtain ⟨l,i,hi,e⟩ := locate (j-index k) (by omega)
  have h : j=index k+ray l-436+i := by omega
  rw [h,write,put,put,retained _ _ _ _ _ hi,retained _ _ _ _ _ hi,alter]
  by_cases eq : l=0
  · subst l
    rw [Nat.zero_add,if_pos rfl,show ray 0=0 by rfl]
    by_cases lo : i=347
    · subst i
      rw [if_pos rfl,if_neg (by omega),if_pos (by omega)]
    by_cases up : i=435
    · subst i
      rw [if_neg (by decide),if_pos rfl,if_pos (by omega)]
    rw [if_neg lo,if_neg up,if_neg (by omega),if_neg (by omega),if_neg lo,if_neg up]
  have low : index k+ray l-436+i≠index k-89 := by unfold ray;omega
  have upper : index k+ray l-436+i≠index k-1 := by unfold ray;omega
  rw [if_neg (show l+k≠k by omega),if_neg upper,if_neg low]

private theorem command_updated (c a b : Bool) :
    command c a (updated c b)=(a,b) := by decide +revert

theorem at_write (p : Program) (c : Bool) (k : Nat) (a b : Bool) :
    run (seed (alter p k (a,b)) c) (clock k+48)=
      assign (entry p c k) (index k) a (updated (eval p c k) b) := by
  let j := index k
  let x := eval p c k
  let q := alter p k (a,b)
  have h : Ready (entry p c k) j x (skip p k) := orbit p c k
  have e : Ready (entry q c k) j x (skip q k) := by
    have t : eval q c k=eval p c k :=
      eval_eq c (by intro i lt;simp [q,alter,show i≠k by omega])
    have z := orbit q c k
    rwa [t] at z
  have u := screen e
  have v := changed h a (updated x b)
  have h0 : skip q k 0=(a,b) := by simp [skip,q,alter]
  have h1 : skip q k 1=skip p k 1 := by simp [skip,q,alter]
  rw [h0,h1] at u
  rw [panel,command_updated] at v
  rw [run_add]
  change run (entry q c k) 48=assign (entry p c k) j a (updated x b)
  funext i
  by_cases inside : j-824≤i ∧ i≤j+47
  · let l := (i-(j-824)).toNat
    have lt : l<n48 x := by unfold l n48;split <;> omega
    have r := (u l lt).symm.trans (v l lt)
    rwa [show j-824+↑l=i by unfold l;omega] at r
  rw [assign,put,if_neg (by omega),put,if_neg (by omega)]
  apply light_cone
  intro m lo hi
  rw [show entry q c k=write (entry p c k) j a b from at_entry p c k a b,
    write,put,if_neg (by omega),put,if_neg (by omega)]

end Rule30.Diamond
