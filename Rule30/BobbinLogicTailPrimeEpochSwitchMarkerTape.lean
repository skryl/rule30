import Rule30.BobbinLogicTailPrimeEpochSwitchMarkerRead

/-! Physical Rule 30 execution of a finite list of independent operand
pairs. At every split the control is a literal cell, and the unconsumed
suffix agrees with its initial values on the corresponding eastward rays. -/

namespace Rule30.WriteChain.Marker

def seed (outer : Row) (p : Int) (c : Bool) (xs : List Op) : Row := fun z =>
  if z ≤ p ∧ p-z < ↑(width xs.length) then prepare c xs (p-z).toNat else outer z

theorem exterior (outer : Row) (p : Int) (c : Bool) (xs : List Op) (z : Int)
    (h : p < z ∨ z ≤ p-↑(width xs.length)) : seed outer p c xs z = outer z := by
  exact if_neg (by omega)

theorem pin (outer : Row) (p : Int) (c b : Bool) (xs : List Op) (z : Int)
    (hz : z≠p) : seed outer p c xs z = seed outer p b xs z := by
  rw [seed,seed]
  split
  · exact independentTail _ _ _ _ (by omega)
  · rfl

theorem initial (outer : Row) (p : Int) (c : Bool) (xs : List Op) :
    Ready (slice (seed outer p c xs) p 0) c xs := by
  intro j hj
  rw [slice,run,seed,if_pos (by omega)]
  congr 1
  omega

/-- At any split of the *same* installed program, its next operation has
the right inputs and complete physical suffix. -/
theorem execution (outer : Row) (p : Int) (c : Bool) (xs ys : List Op) :
    let s := slice (seed outer p c (xs++ys)) p
    let t := cost xs.length ys.length
    Ready (s t) (compute c xs) ys ∧
    Marked (s t) (compute c xs) ∧
    ∀ j, 4 ≤ j → j < width ys.length → s t j = s 0 (2*t+j) := by
  dsimp only
  rw [physical]
  have h := initial outer p c (xs++ys)
  exact ⟨h.consume,h.consume.mark,h.unread⟩

/-- Each write changes a distinct ray that originally held its operand.
The next write uses the generated control. Bits marked x and y are literal
both at installation and at the start of their operation. -/
theorem write (outer : Row) (p : Int) (c x y : Bool) (xs ys : List Op) :
    let s := slice (seed outer p c (xs++(x,y)::ys)) p
    let t := cost xs.length (ys.length+1)
    let d := delay (width ys.length)
    let u := compute c xs
    Marked (s t) u ∧ s 0 (2*(t+d)-1) = x ∧ s 0 (2*(t+d)) = y ∧
      s t (2*d-1) = x ∧ s t (2*d) = y ∧
      Marked (s (t+d)) (gate u x y) ∧ Ready (s (t+d)) (gate u x y) ys := by
  let s := slice (seed outer p c (xs++(x,y)::ys)) p
  let t := cost xs.length (ys.length+1)
  let d := delay (width ys.length)
  let u := compute c xs
  have hd : 4≤d := delayMin _
  have hw := room ys.length
  obtain ⟨h,m,r⟩ := execution outer p c xs ((x,y)::ys)
  change Ready (s t) u ((x,y)::ys) at h
  change ∀j, 4 ≤ j → j < width ((x,y)::ys).length → s t j = s 0 (2*t+j) at r
  have a : 2*d < width ((x,y)::ys).length := by
    rw [List.length_cons,width]
    unfold d
    omega
  have b : 2*d-1 < width ((x,y)::ys).length := by omega
  have hx : s t (2*d-1)=x := by
    rw [h _ b,prepare]
    exact (literals d hd u x y (prepare false ys)).2.1
  have hy : s t (2*d)=y := by
    rw [h _ a,prepare]
    exact (literals d hd u x y (prepare false ys)).2.2
  have next : Ready (s (t+d)) (gate u x y) ys := by
    unfold s
    rw [physical,plus,←physical]
    exact h.move
  refine ⟨m,?_,?_,hx,hy,next.mark,next⟩
  · change s 0 (2*(t+d)-1)=x
    rw [show 2*(t+d)-1=2*t+(2*d-1) by omega,←r _ (by omega) b,hx]
  · change s 0 (2*(t+d))=y
    rw [Nat.mul_add,←r _ (by omega) a,hy]

end Rule30.WriteChain.Marker
