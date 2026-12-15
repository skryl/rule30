import Rule30.DoubleRelayJointRead

/-!
The checkpoint actually reuses the two signed writes. Edit either
write at its own date. At the next checkpoint the row is again
legal, with a different unbounded balance and the same program.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
open Ruler

variable {x z : Row} {q a b u v : Bool} {n y r : Nat}

theorem Code.east (h : Code x q a b) (g : Code z q u v) :
    ∀ j≥0, x j=z j := by
  have f (p s : Bool) : word q p s=word q false false ^^^ (s.toNat+2*p.toNat) := by
    cases q <;> cases p <;> cases s <;> rfl
  intro j hj
  have t (p s : Bool) : (s.toNat+2*p.toNat).testBit (j+2).toNat=false := by
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le (show s.toNat+2*p.toNat<2^2 by cases p <;> cases s <;> decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [h j (by omega),g j (by omega),f a b,f u v,Nat.testBit_xor,Nat.testBit_xor,t,t]

theorem shifted (x : Row) (t : Nat) : frame (view x) t=view (frame x t) := by
  funext j
  unfold view frame
  rw [Recurrent.translate,show j+↑t-1=j-1+↑t by omega]

theorem Code.writes (h : Code x q a b) :
    low (frame x 2)=(a ^^ q) ∧ high (frame x 2)=(b ^^ a) ∧
    high (frame x 4)=(b ^^ a ^^ ((a ^^ q) && q)) := by
  obtain ⟨s,e,t,r⟩ := gate h.live
  have k := toffoli s
  have w := h.live.act.1
  rw [e,t,r,w] at k
  have l : A (view x)=a := h.bits.2.1
  have m : B (view x)=b := h.bits.2.2
  rw [l,m] at k r
  rw [l] at w
  change A (frame (view x) 2)=_ at w
  change B (frame (view x) 2)=_ at r
  change B (frame (frame (view x) 2) 2)=_ at k
  rw [←Ruler.add,shifted] at k
  rw [shifted] at r w
  exact ⟨w,r,k⟩

def lowEdit (x : Row) := Recurrent.toggle (frame x 2) (-1)
def highEdit (x : Row) := Recurrent.toggle (frame x 4) (-2)
def cut (x : Row) (d : Bool) :=
  if d then frame (lowEdit x) 254 else frame (highEdit x) 252

theorem Code.sameLow (h : Code x q a b) (g : Code z q (!a) (!b)) :
    ∀ j≥ -2, lowEdit x j=frame z 2 j := by
  intro j hj
  rcases (show j= -2 ∨ j= -1 ∨ 0≤j by omega) with rfl | rfl | r
  · change high (frame x 2)=high (frame z 2)
    rw [h.writes.2.1,g.writes.2.1]
    cases a <;> cases b <;> rfl
  · change (!low (frame x 2))=low (frame z 2)
    rw [h.writes.1,g.writes.1]
    cases a <;> cases q <;> rfl
  rw [lowEdit,Recurrent.toggle,if_neg (by omega)]
  exact Ruler.same (h.east g) 2 j r

theorem Code.sameHigh (h : Code x q a b) (g : Code z q a (!b)) :
    ∀ j≥ -2, highEdit x j=frame z 4 j := by
  intro j hj
  by_cases e : j= -2
  · subst j
    change (!high (frame x 4))=high (frame z 4)
    rw [h.writes.2.2,g.writes.2.2]
    cases a <;> cases b <;> cases q <;> rfl
  rw [highEdit,Recurrent.toggle,if_neg e]
  apply Ruler.same (a:= -1) _ 4 j (by omega)
  intro i hi
  by_cases o : i= -1
  · subst i
    exact h.bits.2.1.trans g.bits.2.1.symm
  exact h.east g _ (by omega)

theorem Code.cut (h : Code x q a b) (d : Bool) :
    Code (Machine.cut x d) (!q) (a ^^ d ^^ q) ((!b) ^^ ((a ^^ d) && q)) := by
  let z : Row := fun j => (word q (a ^^ d) (!b)).testBit (j+2).toNat
  have g : Code z q (a ^^ d) (!b) := fun _ _ => rfl
  have e : ∀ j≥ -2, Machine.cut x d j=next z j := by
    cases d
    · intro j hj
      rw [Machine.cut,if_neg (by decide),next,show 256=4+252 by rfl,Ruler.add]
      exact Ruler.same (h.sameHigh (by simpa only [Bool.xor_false] using g)) 252 j hj
    intro j hj
    rw [Machine.cut,if_pos rfl,next,show 256=2+254 by rfl,Ruler.add]
    exact Ruler.same (h.sameLow (by simpa only [Bool.xor_true] using g)) 254 j hj
  intro j hj
  exact (e j hj).trans (g.step j hj)

theorem Edge.toggle (h : Edge x r) (j : Int) (hj : -(r:Int)<j) :
    Edge (Recurrent.toggle x j) r := by
  constructor
  · rw [Recurrent.toggle,if_neg (by omega),h.one]
  intro i hi
  rw [Recurrent.toggle,if_neg (by omega),h.west _ hi]

theorem Edge.cut (h : Edge x (512*n+3)) (d : Bool) :
    Edge (Machine.cut x d) (512*(n+1)+3) := by
  cases d
  · rw [Machine.cut,if_neg (by decide),highEdit,show 512*(n+1)+3=512*n+3+2*4+2*252 by omega]
    exact ((h.many 4).toggle (-2) (by omega)).many 252
  rw [Machine.cut,if_pos rfl,lowEdit,show 512*(n+1)+3=512*n+3+2*2+2*254 by omega]
  exact ((h.many 2).toggle (-1) (by omega)).many 254

def alternate (q : Bool) (n y : Nat) (d : Bool) :=
  value q n (bit y ^^ d) (!bit (y/2))

theorem different (q : Bool) (n y : Nat) (d : Bool) : alternate q n y d≠y := by
  have g : bit (alternate q n y d/2)=(!bit (y/2)) := (fits q n _ _).2.2
  intro e
  rw [e] at g
  exact (show ∀ b : Bool, b≠(!b) by decide) _ g

theorem Installed.cut (h : Installed x q n y) (d : Bool) :
    Installed (Machine.cut x d) (!q) (n+1) (alternate q n y d+q.toNat) := by
  obtain ⟨w,l,r⟩ := fits q n (bit y ^^ d) (!bit (y/2))
  constructor
  · exact h.edge.cut d
  · rw [advance];unfold alternate;omega
  change bit (alternate q n y d)=_ at l
  change bit (alternate q n y d/2)=_ at r
  have a := h.body.cut d
  rw [←l,←r] at a
  cases q
  · simpa only [Bool.toNat_false,Nat.add_zero,Bool.and_false,Bool.xor_false] using a
  simp only [Bool.toNat_true,(digits _).1,(digits _).2]
  simpa only [Bool.and_true,Bool.xor_true] using a

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
