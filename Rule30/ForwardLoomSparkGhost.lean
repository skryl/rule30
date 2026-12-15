import Rule30.ForwardLoomSparkRead

/-! Reject a genuine but unaligned singleton parse at every negative
opening. The scheduled strobe is never a legal Queue move there. -/
namespace Rule30.ForwardLoom.Spark.Source
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch twice)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock comparison position precision)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, limit → scope

private theorem low (a h r s t : Nat) (b : 2^(h+6)∣t)
    (u : r%64=0) (v : s%64=7)
    (e : a+2^h*r=t+2^h*s) : a%2^(h+6)=2^h*7 := by
  obtain ⟨k,rfl⟩ := b
  rw [Nat.pow_add,show 2^6=64 by decide,Nat.mul_assoc,←Nat.mul_add] at e
  have g : r≤64*k+s := Nat.le_of_mul_le_mul_left (by omega) (Nat.two_pow_pos h)
  have q : a=2^h*(64*k+s-r) := by rw [Nat.mul_sub];omega
  rw [q,Nat.pow_add,Nat.mul_mod_mul_left,show 2^6=64 by decide,show (64*k+s-r)%64=7 by omega]

theorem ghost (n j : Nat) (l : j<n+1) :
    let c := clock n (launch 0 (input n j))
    c.parse (c.row (age n)) (order n j) [true]=true := by
  obtain ⟨u,v,g,f⟩ := common n j l
  have d := gap (group true (countU n j)) u v
  have p : scope 0 (group true (countU n j))+1=order n j := by
    rw [scope,groupSize,order];omega
  dsimp only at d
  rw [p,←g,←f] at d
  have z : order n j+6≤3*index n := by
    have b := margin n
    unfold size at b
    unfold order countU
    omega
  dsimp only
  rw [Clock.parse,Clock.test,Rotor.Front.Pair.Compass.Queue.formula (order n j) [true],precision]
  change (launch 0 (input n j)+age n)%2^(order n j+6)=
    (2^(order n j)*7)%2^(order n j+6)
  rw [Nat.mod_eq_of_lt (a:=2^(order n j)*7) (by
    rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos _))]
  apply low _ _ (32*digit v) (7+32*digit u) (2^(3*index n)) (Nat.pow_dvd_pow 2 z)
  · have := twice v;omega
  · have := twice u;omega
  have a := arrival n
  omega

private theorem smaller {n j k : Nat} {u v : Word}
    (l : precision k v≤precision j u)
    (a : n%2^(precision j u)=launch j u%2^(precision j u))
    (b : n%2^(precision k v)=launch k v%2^(precision k v)) : k=j ∧ v=u := by
  have e := Nat.pow_dvd_pow 2 l
  rw [←Nat.mod_mod_of_dvd n e,a,Nat.mod_mod_of_dvd _ e] at b
  have h := position b
  subst k
  exact ⟨rfl,((comparison ..).mp b).symm⟩

theorem unique {c : Clock} {n j k : Nat} {u v : Word}
    (a : c.parse (c.row n) j u=true) (b : c.parse (c.row n) k v=true) : k=j ∧ v=u := by
  rw [Clock.parse,c.test] at a b
  rcases Nat.le_total (precision k v) (precision j u) with l|l
  · exact smaller l a b
  obtain ⟨d,e⟩ := smaller l b a
  exact ⟨d.symm,e.symm⟩

theorem unrelated (n j : Nat) (l : j<n+1) (k : Nat) (v : Word) :
    let c := clock n (launch 0 (input n j))
    c.parse (c.row (age n)) k v=true ↔ k=order n j ∧ v=[true] := by
  refine ⟨unique (ghost n j l),?_⟩
  rintro ⟨rfl,rfl⟩
  exact ghost n j l

theorem unaligned (n j : Nat) (l : j<n+1) (i : Nat) (v : Word) :
    let c := clock n (launch 0 (input n j))
    c.parse (c.row (age n)) (3*i) v=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have a := ((unrelated n j l _ _).mp h).1
  unfold order at a
  omega

end Rule30.ForwardLoom.Spark.Source
