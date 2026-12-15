import Rule30.CompassGrowthCounterRacePairTagDelay

/-!
An exact asynchronous empty test. At every ordinary tick read
sites 6 through 10, lowest site first, and accept 11100 or 00111.
It never needs the phase, the suffix length, or a reader position.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Cancel (meet)
open Queue.Flare (bit)
open Center.Reverse (word short crop)

def vacant (z : Row) := word z 6 5=7 ∨ word z 6 5=28
def emptyAt (z : Row) (t : Nat) := vacant (run z t) ∧ ∀i<t,¬vacant (run z i)

private theorem low (z : Row) :
    word z 6 9%32=word z 6 5 := by
  have g (k : Nat) (h : 5≤k) : word z 6 (k+1)%32=word z 6 k%32 := by
    have d : 32 ∣ 2^k := Nat.pow_dvd_pow 2 h
    rw [←Nat.mod_mod_of_dvd _ d,crop]
  rw [g 8 (by decide),g 7 (by decide),g 6 (by decide),crop z 6 5]

private theorem exclude (p : Nat) (h : p<11) :
    ∀i : Fin 512,(Cancel.limit p).testBit i.val=true → i.val%32≠7 ∧ i.val%32≠28 := by
  rcases show p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem shielded {p : Nat} {z : Row} (h : Cancel.Held z p) (l : p<11) : ¬vacant z := by
  have f := exclude p l ⟨word z 6 9,short ..⟩ h.2
  dsimp only at f
  rw [low] at f
  exact fun e => e.elim f.1 f.2

theorem always (t : Nat) : ¬vacant (run ether t) := by
  let w (v : Nat) (j : Int) := bit (12+39*↑v+j)
  have g : run ether t=w (t%11) := by
    funext j
    rw [periodic]
    apply Queue.Flare.same
    omega
  rw [g]
  have h : ∀i : Fin 11,¬vacant (w i.val) := by unfold vacant w;decide +kernel
  exact h ⟨_,by omega⟩

theorem open_side {t n : Nat} (k : Kind) (h : t<meet n) : ¬vacant (run (board n k) t) := by
  have h0 := fields n k
  have u : word (run (board n k) t) 6 5=word (run ether t) 6 5 := by
    apply Center.words_equal
    intro j e
    exact ahead (by unfold Cancel.right meet Cancel.base at *;omega)
      (by unfold head;unfold meet Cancel.base at h;omega)
  rw [vacant,u]
  exact always _

theorem long_exact (n : Nat) : emptyAt (board n (some false)) (turn n) := by
  rw [turn_eq]
  refine ⟨.inr ((after_write n 8 (by decide)).2.mpr rfl),?_⟩
  intro t h
  by_cases p : t<meet n
  · exact open_side _ p
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt p)
  obtain ⟨a,b⟩ := after_write n j (by omega)
  exact fun v => v.elim a (fun e => by have d := b.mp e;omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
