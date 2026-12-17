import Rule30.BobbinStationArrayTrace

/-!
Uniform unbounded lengths and distances, with one and the same
279-site observer. The first theorem places arbitrarily many earlier
banks west of that observer. The second finds later banks beyond any
address without changing the installation.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Array
open Flight (span site)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

theorem earlier (len count distance : Nat) :
    let s := List.replicate len false
    ∃ m n, depth s≤m ∧ count<n ∧
      (∀ t, ¬detector.fires (run (input m n s false false) t)) ∧
      ∀ k≤count, ∀ i<s.length,
        address m n k s i< -(distance:Int) ∧
        input m n s false false (address m n k s i)=false ∧
        ∀ mask, Earliest s mask i →
          let f := compare m n k s false false mask
          detector.fires (f (check m n i)) ∧ ∀ t<check m n i, ¬detector.fires (f t) := by
  let s := List.replicate len false
  let m := depth s+distance
  have bound : depth s≤m := by unfold m;omega
  refine ⟨m,count+1,bound,by omega,silent m _ len bound,?_⟩
  intro k hk i hi
  refine ⟨?_,fresh _ _ _ _ _ _ hi,
    fun mask e => firstReport _ _ _ mask _ bound (by omega) e⟩
  have a : span m (count+1)=span m count+2^m := Nat.succ_mul _ _
  have l : span m k≤span m count := Nat.mul_le_mul_right _ hk
  have d : m<2^m := Nat.lt_two_pow_self
  have f : m=335+store s+distance := rfl
  have b := (bounds s hi).2
  change site m (count+1) k (slot s i)<_
  unfold site
  omega

theorem farther (m n : Nat) (s : List Bool) (p q : Bool) (bound : depth s≤m)
    (limit : Nat) :
    ∃ k, n<k ∧ ∀ i (hi : i<s.length),
      ↑limit<address m n k s i ∧ input m n s p q (address m n k s i)=false ∧
      copy m n k s p q (read i+552) 1=s[i]'hi := by
  refine ⟨n+(limit+1),by omega,?_⟩
  intro i hi
  have a : span m (n+(limit+1))=span m n+span m (limit+1) := Nat.add_mul _ _ _
  have g : limit+1≤span m (limit+1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have b := bounds s hi
  exact ⟨by unfold address site;omega,fresh _ _ _ _ _ _ hi,
    (observed m n _ s p q bound hi).2.2.2.1⟩

end Rule30.Quad.Command.BobbinStation.Bank.Array
