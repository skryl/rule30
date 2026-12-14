import Rule30.CompassTurnVisits

/-!
On either arm the selected bit can survive all intermediate
commands through a later command that interrogates it.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn
open Gray (index state)

theorem sameBand {n j k : Nat} (a : 2^j*k≤n) (b : n<2^j*(k+1)) :
    (state n).record j=(state k).record 0 := by
  have f := Gray.suffix n j 0
  have z := Nat.two_pow_pos j
  rw [Nat.zero_add,
    show n/2^j=k by
      have u := (Nat.le_div_iff_mul_le z).mpr (Nat.mul_comm k _ ▸ a)
      have v := (Nat.div_lt_iff_lt_mul z).mpr (Nat.mul_comm (k+1) _ ▸ b)
      omega] at f
  exact f

theorem farRetained (j n : Nat) (a : step (top j)≤n) (b : n≤top (j+2)) :
    (state n).record (j+1)=true := by
  have p := Nat.two_pow_pos j
  rw [(crest j).2.2.1] at a
  rw [top,Nat.pow_add] at b
  rw [sameBand (k:=1) (by rw [Nat.pow_succ];omega) (by rw [Nat.pow_succ];omega)]
  rw [Gray.record];decide

theorem nearRetained (j n : Nat) (a : step (near j)≤n) (b : n≤top (j+4)) :
    (state n).record j=false := by
  have p := Nat.two_pow_pos j
  rw [(close j).2.2.1] at a
  rw [top,Nat.pow_add] at b
  rw [sameBand (k:=15) (by omega) (by omega)]
  rw [Gray.record];decide

theorem align (j : Nat) : top j+2^j=top (j+1) ∧ near j+2^j=top (j+4) := by
  have p := Nat.two_pow_pos j
  unfold top near
  rw [Nat.pow_add 2 j 4,Nat.pow_succ]
  omega

theorem both (n bound : Nat) :
    ∃ j, bound<j ∧ Hit n (top j) ∧ Hit (top j) (top (j+2)) ∧
      Hit (top (j+2)) (near j) ∧ Hit (near j) (top (j+4)) := by
  let k := n+bound+1
  have pos : k+1<2^(k+1) := Nat.lt_two_pow_self
  have f := reach (show n<2^(k+1) by unfold k at *;omega)
  rcases f with u|u
  · exact ⟨k,by unfold k;omega,u,cycle _,paths _⟩
  exact ⟨k+1,by unfold k;omega,u,cycle _,paths _⟩

namespace Panel
variable (q : Panel)

theorem crestWrite (j : Nat) :
    (q.write (top (j+1)) (j+1) ^^ q.bias (j+1))=true ∧
      q.entry (top (j+2)) (q.tap (j+2))=true ∧
      q.entry (top (j+2)) (q.selector (j+2))=true := by
  have a := (q.long (crest j).1 (crest j).2.1).2.2.2.2.2.2
  have b := q.launch (crest (j+2)).1
  have e := Nat.two_pow_pos j
  rw [(align j).1,farRetained j _ (Nat.le_refl _) (by rw [(crest j).2.2.1,top,Nat.pow_add];omega)] at a
  exact ⟨a,b.1,b.2.1⟩

theorem closeWrite (j : Nat) :
    (q.write (near j) j ^^ q.bias j)=false ∧
      q.entry (top (j+4)) (q.tap (j+1))=false ∧
      q.entry (top (j+4)) (q.selector (j+1))=false := by
  have u := q.forward (close j).1
  have a := (q.short (close j).1 (close j).2.1).2.2.2
  have e := Nat.two_pow_pos j
  rw [nearRetained j _ (Nat.le_refl _) (by rw [(close j).2.2.1,top,Nat.pow_add];omega)] at a
  dsimp only at u
  rw [a,(align j).2] at u
  exact ⟨a,u.1,u.2.1⟩

end Panel
end Rule30.Rotor.Front.Pair.Compass.Turn
