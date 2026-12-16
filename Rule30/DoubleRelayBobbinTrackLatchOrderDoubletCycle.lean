import Rule30.DoubleRelayBobbinTrackLatchOrderDoubletGain

/-! The four highs within a terminal cycle all supply a usable
doublet. Any cofinal set of intact pairs suffices. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Doublet
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur (heads)
open Rotor.Front.Pair.Compass
open Miss (T U F later)
open Sparse (W Gain)
set_option Elab.async false
variable {P v : Word} {H : Prop} {a b c j : Nat}

set_option maxRecDepth 8192
variable {r y : Nat → Nat}

theorem length (P : Word) {i : Nat} (d : High (seed P) i) :
    let m := (iterateSource CTS.next (seed P) i).tape.length
    m=6 ∨ m=8 ∨ m=10 := by
  rw [high_iff] at d
  have e := Weave.middleAt (machine P).compile (false,[false])
  have f := Weave.middleAt (machine P).compile (true,[false])
  rw [show 8*(false,[false]).2.length=8 by rfl] at e
  rw [show 8*(true,[false]).2.length=8 by rfl] at f
  dsimp only
  generalize h : (iterateSource CTS.next (seed P) i).tape.length=m
  rw [←Nat.div_add_mod i 40,Code.plus,cycle] at h
  rcases d with t|t|t|t <;> rw [t] at h
  · exact .inr (.inl h.symm)
  · rw [seed,show 10=8+2 by rfl,Code.plus,e] at h
    exact .inr (.inr h.symm)
  · rw [seed,half] at h
    exact .inr (.inl h.symm)
  rw [seed,show 34=20+(8+6) by rfl,Code.plus,half,Bool.not_false,Code.plus,f] at h
  exact .inl h.symm

theorem growth (P v : Word) (j : Nat) : j<W P v j := by
  have m : 3*j<2^(3*j) := Nat.lt_two_pow_self
  have p : 2^(3*j)≤U P j := Nat.le_mul_of_pos_left (2^(3*j)) ((Queue.panel (table P)).e.positive _)
  have k : U P j≤W P v j := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  omega

theorem late (h : Emitter P v H) (z : H) :
    ∃k,∀j,k≤j → High (initial P v) j → Short P v j := by
  obtain ⟨k,u⟩ := h.stable z
  refine ⟨k,?_⟩
  intro j d e
  have q : iterateSource CTS.next (initial P v) j =
      iterateSource CTS.next (seed P) (j-k) := by
    rw [show j=k+(j-k) by omega,Code.plus,show iterateSource CTS.next (initial P v) k=seed P from
      (u 0).1,Nat.add_sub_cancel_left]
  rw [High,q] at e
  have f := length P (i:=j-k) e
  rw [Short,q]
  dsimp only at f
  omega

def Intact (P v : Word) (r : Nat → Nat) :=
  ∀t,∃i j,t≤j ∧ r i=2*j ∧ r (i+1)=2*j+1 ∧ High (initial P v) j

theorem recurring (h : Emitter P v H) (s : ∀i,r i<r (i+1)) (g : Gain (D P v) r y)
    (p : Intact P v r) (t : Nat) : (∃i,t≤i ∧ Hit y i) ↔ H := by
  constructor
  · rintro ⟨_,_,e⟩;exact sound h s g e
  intro z
  obtain ⟨k,u⟩ := late h z
  obtain ⟨i,j,d,q,w,e⟩ := p (k+M P v (r 0)+r t)
  have b : t≤i := by
    by_cases m : i<t
    · have f := Missing.ordered s (i+1) t m
      have l := s i
      omega
    omega
  exact ⟨i,b,fires h s g (u j (by omega) e)
    (by have := growth P v j;omega) q w⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order.Doublet
