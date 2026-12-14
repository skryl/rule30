import Rule30.PairGate

/-!
Every stage uses the same two column histories for all four
initial pairs. This prepares the unused commands without either
input and keeps them correct when the gate advances.
-/
namespace Rule30.Rotor.Front.Pair
open Ruler
open Pulse (address place address_place place_address)

def material (p : Program) (i d : Nat) : Bool :=
  if h : d<width (p i) then (ticket (p i)).testBit (width (p i)-1-d)
  else material p (i+1) (d-width (p i)) ^^ frame (fun j =>
    if j<seam (p i) then
      if _h : address j<d then material p i (address j) else false
    else (ticket (p i)).testBit (j-seam (p i)).toNat) (duration (p i)) (place d)
termination_by d
decreasing_by all_goals have := width_pos (p i);omega

def reference (p : Program) (i : Nat) : Row := fun j =>
  if j<seam (p i) then material p i (address j)
  else (ticket (p i)).testBit (j-seam (p i)).toNat

def Active (p : Program) (i : Nat) (s : State) (y : Row) :=
  Face s y ∧ ∀ j, j< -2457 → y j=material p i (address j)

def start (p : Program) (s : State) : Row := fun j =>
  if j< -2457 then material p 0 (address j) else (head s).testBit (j+2457).toNat

variable {p : Program} {i d : Nat} {s : State} {y : Row} {j : Int}

theorem initial (p : Program) (s : State) : Active p 0 s (start p s) := by
  refine ⟨Face.of_head _ (fun k => ?_),fun _ h => if_pos h⟩
  rw [start,if_neg (by omega),show ((-2457:Int)+k+2457).toNat=k by omega]

theorem Active.enter (h : Active p i s y) : Enter (p i) s y := by
  refine Pair.enter h.1 (fun k hk => ?_)
  rw [h.2 _ (by unfold seam;omega),material,dif_pos (by unfold address seam;omega),
      show width (p i)-1-address (seam (p i)+k)=k by unfold address seam;omega]

private theorem inverse (hd : width (p i)≤d) :
    frame (reference p i) (duration (p i)) (place d)=material p (i+1) (d-width (p i)) := by
  let z : Row := fun j =>
    if j<seam (p i) then
      if _h : address j<d then material p i (address j) else false
    else (ticket (p i)).testBit (j-seam (p i)).toNat
  have u : ∀ k, place d<k → reference p i k=z k := by
    intro k hk
    unfold reference z
    split
    · rw [dif_pos (by have := width_pos (p i);unfold address;unfold place at hk;omega)]
    rfl
  have a := Pulse.unique u (duration (p i))
  have low : place d<seam (p i) := by unfold place seam;omega
  have b : z (place d)=false := by simp [z,low,address_place]
  have v : reference p i (place d)=material p i d := by simp [reference,low,address_place]
  rw [v,b,Bool.xor_false] at a
  have w : material p i d=(material p (i+1) (d-width (p i)) ^^ frame z (duration (p i)) (place d)) := by
    rw [material,dif_neg (by omega)]
  rw [w] at a
  exact (show ∀ u v x : Bool, (u ^^ x)=(v ^^ x) → u=v by decide) _ _ _ a

private theorem witness (p : Program) (i : Nat) :
    Enter (p i) (true,false) (reference p i) := by
  apply Pair.enter
  · apply Face.of_head
    intro k
    rw [reference,if_neg (by unfold seam;omega),
        show ((-2457:Int)+k-seam (p i)).toNat=width (p i)+k by unfold seam;omega,
        ← Nat.testBit_shiftRight]
    rw [show ticket (p i) >>> width (p i)=head (true,false) by cases p i <;> decide +kernel]
  intro k _
  rw [reference,if_neg (by omega),show (seam (p i)+k-seam (p i)).toNat=k by omega]

theorem Active.next (h : Active p i s y)
    (cert : ∀ c s, Cert c s) :
    Active p (i+1) (act (p i) s) (shift (frame y (duration (p i))) (-↑(width (p i)))) := by
  obtain ⟨f,cols⟩ := (cert _ _).step h.enter
  have ref := ((cert _ _).step (witness p i)).2
  have same (t : Nat) (le : t≤duration (p i)) (k : Int) (lt : k<seam (p i)) :
      frame y t k=frame (reference p i) t k := by
    induction t generalizing k with
    | zero => rw [origin,origin,h.2 _ (by unfold seam at lt;omega),reference,if_pos lt]
    | succ t ih =>
      have near (z : Int) (u : z≤seam (p i)+1) :
          frame y t z=frame (reference p i) t z := by
        by_cases l : z<seam (p i)
        · exact ih (by omega) _ l
        have m := (cols t (by omega) (z-seam (p i)).toNat (by omega)).trans
          (ref t (by omega) (z-seam (p i)).toNat (by omega)).symm
        rw [show seam (p i)+↑(z-seam (p i)).toNat=z by omega] at m
        exact m
      rw [add,add,tick,tick,near _ (by omega),near _ (by omega),near _ (by omega)]
  refine ⟨f,fun k lt => ?_⟩
  rw [shift,same _ (by omega) _ (by unfold seam;omega),
      ← place_address (j:=k+ -↑(width (p i))) (by omega),
      inverse (by unfold address;omega),
      show address (k+ -↑(width (p i)))-width (p i)=address k by unfold address;omega]

end Rule30.Rotor.Front.Pair
