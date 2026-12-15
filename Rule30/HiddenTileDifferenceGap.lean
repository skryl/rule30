import Rule30.HiddenTileDifference
/-!
No idle segment or idle join contains 010101101.
A bound using the largest actual segment delay keeps the
detector inside the idle region up to the last ten segments.
-/
namespace Rule30.HiddenTile.Difference
open Ruler (frame)
open Pace Pace.Piece

set_option maxHeartbeats 6000000 in
theorem internal (b : Piece) : ∀ t : Fin 17, ∀ i : Fin (span b),
    i.val+9≤span b → (body b t.val >>> i.val)%2^9≠mark := by
  cases b <;> decide +kernel

set_option maxHeartbeats 8000000 in
theorem boundary (a b : Piece) : ∀ t : Fin 17, ∀ k : Fin 9, 1≤k.val →
    ((2^(span a)*body b t.val+body a (t.val+phase b)) >>> (span a-k.val))%2^9≠mark := by
  cases a <;> cases b <;> decide +kernel

theorem window {x : Row} {j i : Int} {k p : Nat}
    (w : Strip x j k p) (lo : j≤i) (hi : i+9≤j+↑k) (h : Strip x i 9 mark) :
    (p >>> (i-j).toNat)%2^9=mark := by
  have sz : mark%2^9=mark := by decide
  conv => rhs;rw [←sz]
  apply Nat.eq_of_testBit_eq
  intro u
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases l : u<9
  · rw [Nat.testBit_shiftRight,←w _ (by omega),←h _ l,
      show j+↑((i-j).toNat+u)=i+↑u by omega]
  simp [l]

theorem clear {x : Row} {j : Int} {p : Nat} {bs : List Piece} (h : Cold x j p bs)
    (i : Int) (lo : j-↑(width bs)≤i) (hi : i+9≤j) : ¬Strip x i 9 mark := by
  induction bs generalizing j p with
  | nil => rw [width] at lo;omega
  | cons b bs ih =>
    rw [width] at lo
    rw [Cold] at h
    by_cases right : j-↑(span b)≤i
    · intro hit
      have z := window h.1 right (by omega) hit
      have e := internal b ⟨p%17,by omega⟩ ⟨(i-(j-↑(span b))).toNat,by omega⟩
        (by dsimp;omega)
      dsimp only [body] at e z
      rw [Nat.mod_mod] at e
      exact e z
    by_cases left : i+9≤j-↑(span b)
    · exact ih h.2 (by omega) left
    intro hit
    cases bs with
    | nil => rw [width] at lo;omega
    | cons a rest =>
      rw [Cold] at h
      have m : 9≤span a := by cases a <;> decide
      have n : 9≤span b := by cases b <;> decide
      let k := (j-↑(span b)-i).toNat
      have z := window (join h.2.1 h.1 (parts _ _).1) (by omega) (by omega) hit
      have e := boundary a b ⟨p%17,by omega⟩ ⟨k,by unfold k;omega⟩ (by dsimp;unfold k;omega)
      dsimp only [body] at e z
      rw [Nat.mod_mod,show (p%17+phase b)%17=(p+phase b)%17 by omega,
        show span a-k=(i-(j-↑(span b)-↑(span a))).toNat by unfold k;omega] at e
      exact e z

variable {x : Row} {j : Int} {bs extra : List Piece}

theorem cutStart (h : Hot x j (bs++extra)) (t : Nat) (ht : t<ticks bs) :
    ∃ k p rest, Cold (frame x t) k p (rest++extra) ∧
      k-↑(width rest)=j-↑(width bs) ∧
      j-↑(width bs)+↑(ticks bs)-87≤k+↑t ∧
      (p+offset rest)%17=(t+offset bs)%17 := by
  induction bs generalizing x j t with
  | nil => simp [ticks] at ht
  | cons b bs ih =>
    rw [List.cons_append] at h
    rw [ticks] at ht
    rw [width,ticks,offset]
    by_cases l : t<cost b
    · have a : cost b≤87 := by cases b <;> decide
      have z := west bs
      exact ⟨_,_,bs,(h.strip t (by omega)).1,by omega,by omega,by omega⟩
    obtain ⟨k,p,r,c,e,f,g⟩ := ih h.next (t-cost b) (by omega)
    rw [←Ruler.add,show cost b+(t-cost b)=t by omega] at c
    have a := reset b
    exact ⟨k,p,r,c,by omega,by omega,by omega⟩

theorem cut (h : Installed x j (bs++extra)) (t : Nat) (ht : t<68+ticks bs) :
    ∃ k p rest, Cold (frame x t) k p (rest++extra) ∧
      k-↑(width rest)=j-↑(width bs) ∧
      j-↑(width bs)+↑(68+ticks bs)-87≤k+↑t ∧
      (p+offset rest)%17=(t+offset bs)%17 := by
  by_cases l : t<68
  · have z := west bs
    exact ⟨j,t,bs,(h.approach t (by omega)).1,rfl,by omega,rfl⟩
  obtain ⟨k,p,r,c,e,f,g⟩ := cutStart h.wake (t-68) (by omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega] at c
  exact ⟨k,p,r,c,e,by omega,by omega⟩

end Rule30.HiddenTile.Difference
