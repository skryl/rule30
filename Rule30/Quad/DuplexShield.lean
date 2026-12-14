import Rule30.Quad.DuplexTransition

/-!
Each incoming command uses the same preparation below a packet.
Even a replacement of the freshly written D bit leaves this
preparation intact. Only two rays lie inside the edit's cone.
-/
namespace Rule30.Quad.Duplex
open Ruler Packet Plan.Packed Glider
open Glider.Courier (Below)

def rim (f : Gate) := middle f false &&& 15

variable {x y z : Row} {j : Int} {f : Gate} {d q b u v : Bool}

private theorem lowCheck (f : Gate) (d : Bool) : agree 4 (middle f d) (rim f)=true := by
  decide +revert +kernel

theorem First.rim (h : First x j b f d q) : Has x j 4 14 :=
  h.upper.split.1.replace (by decide)
    ((show ∀ a,agree 4 (base a) 14=true by decide) b)

theorem Active.rim (h : Active x j f d q) : Has x (j-18) 4 (Duplex.rim f) := by
  have a : Header x (j-18) (middle f d) q := h
  exact a.split.1.replace (by decide) (lowCheck _ _)

theorem beyond (e : Below x z j) {a : Nat} (p : Has x j 4 a) (r : Has z j 4 a) :
    Below (frame x 11) (frame z 11) (j-18) := by
  intro k hk
  unfold frame
  apply light_cone
  intro i _ hi
  by_cases b : i<j
  · exact e i b
  have eq := (p (i-j).toNat (by omega)).symm.trans (r _ (by omega))
  rwa [show j+↑(i-j).toNat=i by omega] at eq

private theorem far (e : ∀ lo,Changes (frame x 2) y j u v lo) (k : Int)
    (a : k<j-20 ∨ (u=false ∧ k<j-18)) : frame y 9 k=frame x 11 k := by
  rw [show (11:Nat)=2+9 by decide,add,frame,frame]
  apply light_cone
  intro i l r
  rw [e i i (by omega) (by omega),if_neg (show i≠j+14 by omega)]
  rcases a with b|⟨b,_⟩
  · rw [if_neg (by omega),Bool.xor_false]
  simp [b]

theorem late (e : ∀ lo,Changes (frame x 2) y j false v lo) :
    Below (frame y 9) (frame x 11) (j-18) :=
  fun k a => far e k (.inr ⟨rfl,a⟩)

set_option maxRecDepth 12000 in
private theorem check (f : Gate) (d : Bool) (l : Fin 4) (u v : Bool) :
    let a := join 1 20 (join 1 2 l.val (beginWord f d)) 14
    agree 2 (evolve (evolve a 2 ^^^ mask 20 u v) 9) (evolve a 11)=true := by
  decide +revert +kernel

theorem First.shield (h : First x j b f d q) (e : ∀ lo,Changes (frame x 2) y j u v lo) :
    Below (frame y 9) (frame x 11) (j-18) := by
  intro k hk
  by_cases c : k<j-20
  · exact far e k (.inl c)
  have p := Amp.pairHas x (j-20)
  have a : Has x (j-20+↑(2:Nat)) 18 (beginWord f d) := by
    rw [show j-20+↑(2:Nat)=j-18 by omega]
    exact h.lower
  have r : Has x (j-20+↑(2+18:Nat)) 4 14 := by
    rw [show j-20+↑(2+18:Nat)=j by omega]
    exact h.rim
  have input := (p.append a).append r
  have m := Glider.after input 2 (m:=20) (by decide)
  have ed := (e (j-20)).has (w:=20) m (by omega) (by decide) (by decide)
  have l := Glider.after ed 9 (m:=2) (by decide)
  have right := Glider.after input 11 (m:=2) (by decide)
  have ok := check f d (Amp.pair x (j-20)) u v
  have left := l.replace (Nat.le_refl _) ok
  have eq := (left (k-(j-20)).toNat (by omega)).symm.trans (right _ (by omega))
  rwa [show j-↑(20:Nat)=j-20 by rfl,show j-20+↑(k-(j-20)).toNat=k by omega] at eq

end Rule30.Quad.Duplex
