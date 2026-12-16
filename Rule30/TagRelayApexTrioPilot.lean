import Rule30.TagRelayApexTrioCompile

/-! A timing signature within the same three-letter alphabet. No
cyclic rotation of a data card can return five to five after six
letters and again eight letters later. One 51-letter permutation
places two such signatures consecutively at a fixed offset. -/
namespace Rule30.TagRelay.Apex.Trio.Pilot
open HiddenTile.Holly.Home.Sixteen (Nibble)

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option Elab.async false

def slice (p : Script) (d k : Nat) : Script := (p.drop d).take k

theorem left (p q : Script) {d k : Nat} (l : d+k≤p.length) :
    slice (p++q) d k=slice p d k := by
  rw [slice,slice,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop];omega)]

theorem right (p q : Script) (d k : Nat) :
    slice (p++q) (p.length+d) k=slice q d k := by
  rw [slice,slice,List.drop_append]

theorem nested (p : Script) {d k : Nat} (u : Nat) {v : Nat} (l : u+v≤k) :
    slice (slice p d k) u v=slice p (d+u) v := by
  rw [slice,slice,slice,List.drop_take,List.drop_drop,List.take_take,Nat.min_eq_left (by omega)]

def double (p : Script) (d : Nat) : Bool :=
  act (slice p d 6) 5==5 && act (slice p (d+6) 8) 5==5

private theorem clean : ∀ i : Index,∀ d : Fin 51,
    double ((deck i).body++(deck i).body) d.val=false := by
  decide +kernel

theorem silent (m : Bool) (a b : Nibble) (d : Nat) (l : d+14≤51) :
    double (slot m a b) d=false := by
  let c := deck (select m a b)
  let r := cut m a b
  let p := c.front r
  let q := c.back r
  have w : p.length+q.length=51 := by
    simp only [p,q,Card.front,Card.back,List.length_cons,length_binary]
    omega
  have h : c.body=p++q := (c.split r).symm
  have z := clean (select m a b) ⟨(p.length+d)%51,by omega⟩
  change double (c.body++c.body) ((p.length+d)%51)=false at z
  change double (q++p) d=false
  have eq (u k : Nat) (lu : d+u+k≤51) :
      slice (c.body++c.body) ((p.length+d)%51+u) k=slice (q++p) (d+u) k := by
    rw [h]
    by_cases v : d<q.length
    · rw [Nat.mod_eq_of_lt (by omega),List.append_assoc,Nat.add_assoc,right,←List.append_assoc]
      exact left _ _ (by rw [List.length_append];omega)
    rw [show (p.length+d)%51=d-q.length by omega,
      left _ _ (by rw [List.length_append];omega)]
    rw [left _ _ (by omega)]
    rw [show d+u=q.length+(d-q.length+u) by omega,right]
  have first := eq 0 6 (by omega)
  simp only [Nat.add_zero] at first
  rw [double,first,eq 6 8 (by omega)] at z
  exact z

/-- The two consecutive signatures start after 14 and 28 letters.
The first 14 act as a permutation fixing five. -/
def lead := binary 51 0x2890a24800

def restore (i : Nibble) : Nibble := [13,15,1,7,6,4,9,8,3,5,2,0,14,12,10,11][i.val]!

theorem restored : ∀ i : Nibble, restore (act lead i)=i := by decide +kernel
theorem length_lead : lead.length=51 := by rw [lead,length_binary]
theorem lead_hits : ∀ d : Fin 38, double lead d.val=true ↔ d.val=14 ∨ d.val=28 := by
  decide +kernel
theorem late : act (slice lead 42 6) 5≠5 := by decide +kernel
theorem test_lead : ∀ i : Nibble, act (slice lead 0 14) i=5 ↔ i=5 := by decide +kernel

def block (f : Table) := lead++compile (f ∘ restore)

theorem length_block (f : Table) : (block f).length=867 := by
  rw [block,List.length_append,length_lead,(geometry _).1]

theorem evaluate (f : Table) (i : Nibble) : act (block f) i=f i := by
  rw [block,act_append,correct,Function.comp_apply,restored]

private theorem placements (f : Table) (n : Nat) : (place f n).length=51*n ∧
    ∀ j : Nat,j<n → ∃m a b,slice (place f n) (51*j) 51=slot m a b := by
  induction n with
  | zero => exact ⟨rfl,fun _ h => by omega⟩
  | succ n ih =>
    simp only [place,List.length_append,length_slot,ih.1]
    refine ⟨by omega,?_⟩
    intro j l
    by_cases h : j<n
    · rw [left _ _ (by have := ih.1;omega)]
      exact ih.2 j h
    refine ⟨Rank.duplicate f n,act (place f n) (Rank.label n),f (Rank.label n),?_⟩
    rw [show 51*j=(place f n).length+0 by have := ih.1;omega,right,slice,List.drop_zero,
      List.take_of_length_le (by rw [length_slot];omega)]

theorem tile (f : Table) (j : Nat) (l : j<17) : slice (block f) (51*j) 51=lead ∧ j=0 ∨
    ∃m a b,slice (block f) (51*j) 51=slot m a b := by
  rw [block]
  cases j with
  | zero =>
    left
    rw [left _ _ (by rw [length_lead];omega),slice,Nat.mul_zero,List.drop_zero,
      List.take_of_length_le (by rw [length_lead];omega)]
    exact ⟨rfl,rfl⟩
  | succ j =>
    right
    rw [show 51*(j+1)=lead.length+51*j by rw [length_lead];omega,right]
    exact (placements (f ∘ restore) 16).2 j (by omega)

end Rule30.TagRelay.Apex.Trio.Pilot
