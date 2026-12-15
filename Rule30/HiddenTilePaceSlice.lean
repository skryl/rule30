import Rule30.HiddenTilePacePulse

/-!
At each tick before arrival, a suffix of untouched pieces remains.
Its upper endpoint lies within 102 cells to the west of, or farther
east than, the final physical endpoint. This uniform margin will
keep a fixed detector inside the idle region on every rejecting input.
-/
namespace Rule30.HiddenTile.Pace
open Ruler (frame)

theorem west (bs : List Piece) : ticks bs≤width bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [ticks,width]
    have : cost b≤span b := by cases b <;> decide
    omega

variable {x : Row} {j : Int} {bs extra : List Piece}

theorem Hot.travel (h : Hot x j (bs++extra)) :
    Hot (frame x (ticks bs)) (j-↑(width bs)) extra := by
  induction bs generalizing x j with
  | nil => simpa [ticks,width,Ruler.origin] using h
  | cons b bs ih =>
    rw [List.cons_append] at h
    rw [ticks,width,Ruler.add,show j-↑(span b+width bs)=j-↑(span b)-↑(width bs) by omega]
    exact ih h.next

theorem Installed.travel (h : Installed x j (bs++extra)) :
    Hot (frame x (68+ticks bs)) (j-↑(width bs)) extra := by
  rw [Ruler.add]
  exact h.wake.travel

theorem Hot.slice (h : Hot x j (bs++extra)) (t : Nat) (ht : t<ticks bs) :
    ∃ k p rest, Cold (frame x t) k p (rest++extra) ∧
      k-↑(width rest)=j-↑(width bs) ∧
      j-↑(width bs)+↑(ticks bs)-102≤k+↑t ∧
      (p+offset rest)%17=(t+offset bs)%17 := by
  induction bs generalizing x j t with
  | nil => simp [ticks] at ht
  | cons b bs ih =>
    rw [List.cons_append] at h
    rw [ticks] at ht
    rw [width,ticks,offset]
    by_cases l : t<cost b
    · have a : cost b≤102 := by cases b <;> decide
      have z := west bs
      exact ⟨_,_,bs,(h.strip t (by omega)).1,by omega,by omega,by omega⟩
    obtain ⟨k,p,r,c,e,f,g⟩ := ih h.next (t-cost b) (by omega)
    rw [←Ruler.add,show cost b+(t-cost b)=t by omega] at c
    have a := reset b
    exact ⟨k,p,r,c,by omega,by omega,by omega⟩

theorem Installed.slice (h : Installed x j (bs++extra)) (t : Nat) (ht : t<68+ticks bs) :
    ∃ k p rest, Cold (frame x t) k p (rest++extra) ∧
      k-↑(width rest)=j-↑(width bs) ∧
      j-↑(width bs)+↑(68+ticks bs)-102≤k+↑t ∧
      (p+offset rest)%17=(t+offset bs)%17 := by
  by_cases l : t<68
  · have z := west bs
    exact ⟨j,t,bs,(h.approach t (by omega)).1,rfl,by omega,rfl⟩
  obtain ⟨k,p,r,c,e,f,g⟩ := h.wake.slice (t-68) (by omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega] at c
  exact ⟨k,p,r,c,e,by omega,by omega⟩

theorem Cold.endOf (h : Cold x j p (bs++extra)) :
    Cold x (j-↑(width bs)) (p+offset bs) extra := by
  induction bs generalizing p j with
  | nil => simpa [offset,width] using h
  | cons b bs ih =>
    rw [List.cons_append,Cold] at h
    rw [offset,width,←Nat.add_assoc,show j-↑(span b+width bs)=j-↑(span b)-↑(width bs) by omega]
    exact ih h.2

end Rule30.HiddenTile.Pace
