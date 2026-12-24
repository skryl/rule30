import Rule30.CouplerStripeQuartetCarryWindow

/-! If two noncongruent phases generate the two source streams,
the actual targets must split and rejoin in each sufficiently late
period. Their controllers need not agree initially. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

variable {x y : Row} {s t L P : Nat} {k l : Int}

theorem Source.mixed (h : Source x s k P) (g : Source y t l P)
    (z : P%6=2 ∨ P%6=4) (n : Nat) (r : P=2^n) (d : Nat) (b : ¬2*P ∣ d)
    (e : ∀i,ray x (s+d+i) k=ray y (t+i) l) :
    Responds (reg x k s) (reg y l t) (setupTime P) (2*P) := by
  have w := (h.later (t:=s+d) (by omega)).sync g z e 8 (by decide)
  have varies : Varies (reg x k s) (reg y l t) := by
    intro u v flat
    apply b
    apply h.full n r d (s+u+setupTime P) v
    intro i htime
    have a := flat (i-s) (by omega)
    have q : target x k (s+d+(i-s))=target y l (t+(i-s)) :=
      w (i-s) (by unfold setupTime at htime;omega)
    rw [show s+d+(i-s)=i+d by omega] at q
    unfold reg at a
    rw [Nat.add_sub_of_le (by omega : s≤i)] at a
    rw [q,←a,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  exact varies.responds (h.loop z) (g.loop z) (by omega)

theorem Responds.reverse {f g : Stream} (h : Responds f g s L) : Responds g f s L := by
  intro u l b
  obtain ⟨i,a,c,d⟩ := h u l b
  exact ⟨i,a,c,by unfold Change;rw [Bool.xor_comm (g i),Bool.xor_comm (g (i+1))];exact d⟩

def Split (x y : Row) (k l : Int) (s t : Nat) :=
  target x k s=target y l t ∧ word x k s≠word y l t ∧
    target x k (s+1)≠target y l (t+1)

theorem Responds.writes (h : Responds (reg x k s) (reg y l t) P L)
    (u : Nat) (a : P≤u) :
    ∃i,u≤i ∧ i<u+L ∧ Split x y k l (s+i) (t+i) := by
  obtain ⟨i,b,c,d,e⟩ := h u a false
  have f : target x k (s+i)=target y l (t+i) :=
    (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ d
  unfold reg at e
  rw [←Nat.add_assoc,←Nat.add_assoc] at e
  have g : target x k (s+i+1)≠target y l (t+i+1) :=
    (show ∀a b : Bool,(a ^^ b)=true → a≠b by decide) _ _ e
  refine ⟨i,b,c,f,?_,g⟩
  intro same
  exact g (by rw [applyWord,applyWord,same,f])

end Rule30.WriteChain.Quartet
