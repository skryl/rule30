import Rule30.ForwardLoomEscortWest

/-! Every cold block contains a synchronizing word. A predecessor
therefore recovers all of the subsequent blocks one tick earlier. -/
namespace Rule30.ForwardLoom.Escort
open HiddenTile Weave
open Ruler (frame)

variable {x y : Row} {j p q : Int} {bs : List Block} {b : Block}

private theorem equal (h : ∀ i, q≤i → i≤p+2 → Rule30.step x i=Rule30.step y i)
    (a : Rule30.step x p=false) (v : Rule30.step x (p+1)=true)
    (w : Rule30.step x (p+2)=false) (i : Int) (l : q-1≤i) (u : i<p) : x i=y i := by
  have f := Siren.sync x p a v w
  have g := Siren.sync y p ((h _ (by omega) (by omega)).symm.trans a)
    ((h _ (by omega) (by omega)).symm.trans v) ((h _ (by omega) (by omega)).symm.trans w)
  have d (k : Nat) (e : q-1≤p-2-↑k) :
      x (p-1-↑k)=y (p-1-↑k) ∧ x (p-2-↑k)=y (p-2-↑k) := by
    induction k with
    | zero =>
      simp only [Int.natCast_zero,Int.sub_zero]
      refine ⟨f.trans g.symm,?_⟩
      rw [show p-2=p-1-1 by omega,Siren.bit x,Siren.bit y,h _ (by omega) (by omega),f,g]
      rfl
    | succ k ih =>
      obtain ⟨r,s⟩ := ih (by omega)
      rw [show p-1-↑(k+1)=p-2-↑k by omega,show p-2-↑(k+1)=p-2-↑k-1 by omega]
      refine ⟨s,?_⟩
      rw [Siren.bit x,Siren.bit y,h _ (by omega) (by omega),s,
        show p-2-↑k+1=p-1-↑k by omega,r]
  by_cases e : i=p-1
  · rw [e,f,g]
  have z := (d (p-2-i).toNat (by omega)).2
  rwa [show p-2-↑(p-2-i).toNat=i by omega] at z

theorem agreement {r : Nat} (h : Cold x j r bs) (g : Cold y j r bs)
    (i : Int) (l : j-↑(width bs)≤i) (u : i<j) : x i=y i := by
  induction bs generalizing j r with
  | nil => rw [width] at l;omega
  | cons b bs ih =>
    rw [Cold] at h g
    rw [width] at l
    by_cases a : i<j-↑(span b)
    · exact ih h.2 g.2 (by omega) a
    let k := (i-(j-↑(span b))).toNat
    have v : k<span b := by unfold k;omega
    rw [show i=j-↑(span b)+↑k by unfold k;omega,h.1 _ v,g.1 _ v]

theorem slide {r : Nat} (h : Cold (frame x 1) (j-1) r bs) :
    Cold (Rule30.step x) j r bs := by
  induction bs generalizing j r with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold] at h ⊢
    constructor
    · intro i hi
      have z := h.1 i hi
      rw [frame,show j-1-↑(span b)+↑i+↑(1:Nat)=j-↑(span b)+↑i by omega] at z
      exact z
    apply ih
    rw [show j-↑(span b)-1=j-1-↑(span b) by omega]
    exact h.2

private def anchor (b : Block) (r : Nat) : Nat :=
  let z := match b with
    | .weigh => 0x2812401443042c03c73c609608d04011b2013412c0b4f144141
    | .turn => 0x3c510504a04900510c10b00f1cf1825823410046c804d04b02d
    | .erase => 0x10c10b00f1cf1825823410046c804d04b02d3c510504a049005
  (z >>> (6*(r%34)))%64

set_option maxHeartbeats 2500000 in
private theorem hasAnchor (b : Block) : ∀ r : Fin 34, let d := anchor b r.val
  d<46 ∧
    (field b r.val).testBit d=false ∧ (field b r.val).testBit (d+1)=true ∧
    (field b r.val).testBit (d+2)=false := by
  cases b <;> decide +kernel

theorem previous {r : Nat} (h : Cold (Rule30.step x) j r (b::bs)) :
    Cold x (j-↑(span b)-1) (r+33+skew b) bs := by
  let z : Row := fun i => if i<j-1 then lower (b::bs) (r+33) (j-2-i).toNat
    else (pair (r+33)).testBit (i-(j-1)).toNat
  have c : Cold z (j-1) (r+33) (b::bs) := by
    apply cold_of_lower
    intro i hi
    simp only [z,if_pos hi]
    rw [show j-1-1=j-2 by omega]
  have a : Cold (Rule30.step z) j r (b::bs) := by
    apply slide
    apply Weave.Cold.adjust (p:=r+33+1) _ (by omega)
    apply Weave.Cold.step (t:=0)
    · rw [Ruler.origin];exact c
    intro i _
    rw [Ruler.origin]
    simp only [z,if_neg (by omega : ¬j-1+↑i<j-1)]
    congr 1
    omega
  let d := anchor b (r%34)
  obtain ⟨ld,d0,d1,d2⟩ := hasAnchor b ⟨r%34,by omega⟩
  change d<46 at ld
  dsimp only [field] at d0 d1 d2
  rw [Nat.mod_mod] at d0 d1 d2
  have big : 48≤span b := by cases b <;> decide
  have k : Strip (Rule30.step x) (j-↑(span b)) (span b) (field b r) := h.1
  rw [Cold] at c
  apply Scale.congruent (x:=z)
  · rw [show j-↑(span b)-1=j-1-↑(span b) by omega]
    exact c.2
  intro i hi hu
  symm
  apply equal (p:=j-↑(span b)+↑d) (q:=j-↑(width (b::bs)))
  · exact fun i lo up => agreement h a i lo (by omega)
  · exact (k _ (by omega : d<span b)).trans d0
  · rw [show j-↑(span b)+↑d+1=j-↑(span b)+↑(d+1) by omega]
    exact (k _ (by omega : d+1<span b)).trans d1
  · rw [show j-↑(span b)+↑d+2=j-↑(span b)+↑(d+2) by omega]
    exact (k _ (by omega : d+2<span b)).trans d2
  · rw [width];omega
  · omega

end Rule30.ForwardLoom.Escort
