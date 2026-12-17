import Rule30.BobbinStationFoldRank

/-!
One fixed alarm for every word and delay. Choose arbitrarily many
earlier crossings before the alarm. All selected source highs fit
chronologically after the last chosen storage tick and before any
possible alarm. The rows in this statement are ordinary Rule 30 rows.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Fold
open Flight (span site)
open Array (read store address instant Earliest)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

theorem aligned (m n k : Nat) (s : List Bool) (p q : Bool) (bound : Array.depth s≤m)
    (gap : k+2<n) :
    let x := input m n s p q
    let u := Source.plan m n (k+1) s.length
    Source.Ordered u ∧
    u.map (Source.sample x)=ForwardLoom.Bobbin.Fifo.Action.result (p::q::s) (Array.Source.circuit s.length) ∧
    ((∃ t,line ForwardLoom.Bobbin.source (Array.Source.tape s p q) t=[]) ↔
      detector.eventually x) ∧
    (∀ i<s.length, x (address m n k s i)=false) ∧
    ∀ r∈u, instant m k s<r.1 ∧ ∀ t, detector.fires (run x t) → r.1<t := by
  refine ⟨Source.ordered _ _ _ _ bound,Source.trace _ _ _ _ _ _ bound,
    Source.physical _ _ _ _ _ bound,fun _ hi => fresh _ _ _ _ _ _ hi,?_⟩
  intro r mem
  refine ⟨?_,Source.precedes _ _ _ _ _ _ bound gap mem⟩
  have h := Array.before m (k+1) k s bound (by omega)
  have e : span m (k+1+1)=span m (k+1)+2^m := Nat.succ_mul _ _
  have pos : 0<2^m := Nat.pow_pos (by decide)
  rcases List.mem_append.mp mem with a|a <;> obtain ⟨v,_,rfl⟩ := List.mem_map.mp a <;>
    simp only [Source.move] <;> omega

theorem earlier (len count distance : Nat) :
    let s := List.replicate len false
    ∃ m n, Array.depth s≤m ∧ count+2<n ∧
      (∀ t, ¬detector.fires (run (input m n s false false) t)) ∧
      ∀ k≤count, ∀ i<s.length,
        address m n k s i< -(distance:Int) ∧
        input m n s false false (address m n k s i)=false ∧
        ∀ mask, Earliest s mask i →
          let f := compare m n k s false false mask
          detector.fires (f (Array.check m n i)) ∧
            ∀ t<Array.check m n i, ¬detector.fires (f t) := by
  let s := List.replicate len false
  let m := Array.depth s+distance
  have bound : Array.depth s≤m := by unfold m;omega
  refine ⟨m,count+3,bound,by omega,silent m _ len bound,?_⟩
  intro k hk i hi
  refine ⟨?_,fresh _ _ _ _ _ _ hi,
    fun mask e => firstReport _ _ _ _ _ _ mask bound (by omega) e ?_ ?_⟩
  · have a : span m (count+3)=span m (count+2)+2^m := Nat.succ_mul _ _
    have l : span m k≤span m (count+2) := Nat.mul_le_mul_right _ (by omega)
    have d : m<2^m := Nat.lt_two_pow_self
    have f : m=335+store s+distance := rfl
    have b := (Array.bounds s hi).2
    change site m (count+3) k (Array.slot s i)<_
    unfold site
    omega
  · simp [s,state,List.take_replicate,List.contains_iff_mem]
  exact List.getElem_replicate _

theorem farther (m n : Nat) (s : List Bool) (p q : Bool) (bound : Array.depth s≤m)
    (limit : Nat) :
    ∃ k, n<k ∧ ∀ i (hi : i<s.length),
      ↑limit<address m n k s i ∧ input m n s p q (address m n k s i)=false ∧
      copy m n k s p q (read i+272) 0=s[i]'hi := by
  refine ⟨n+(limit+1),by omega,?_⟩
  intro i hi
  have a : span m (n+(limit+1))=span m n+span m (limit+1) := Nat.add_mul _ _ _
  have g : limit+1≤span m (limit+1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have b := Array.bounds s hi
  exact ⟨by unfold address site;omega,fresh _ _ _ _ _ _ hi,
    (record m n _ s p q bound hi).2.1⟩

end Rule30.Quad.Command.BobbinStation.Bank.Fold
