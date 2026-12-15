import Rule30.TwoRenewSignWritten

/-!
Four ordinary instructions after the comparison. First update Y
and use DECJZ Y. Its zero branch selects the sign of the update
on X. The last instruction is DECJZ X. Thus both signs and both
post-update zero tests run in sequence.
-/
namespace Rule30.Two.Renewal.Sign
open Feedback.Five (detector)

variable {Q : Type}

def onY (d : Bool) (r : Q) : Instr Q := if d then .decY r r else .incY r
def onX (d : Bool) (r : Q) : Instr Q := if d then .decX r r else .incX r

theorem twoY (p : Q → Instr Q) (e r : Q) (u : Bool → Q) (d : Bool)
    (a : p e=onY d r) (b : p r=.decY (u false) (u true)) (x y : Nat) :
    Two.step p (Two.step p ⟨e,x,y⟩) =
      ⟨u (decide (result y d=0)),x,result y d-1⟩ := by
  have h : Two.step p ⟨e,x,y⟩=⟨r,x,result y d⟩ := by
    cases d <;> by_cases z : y=0 <;> simp [Two.step,onY,a,z,result]
  rw [h]
  by_cases z : result y d=0 <;> simp [Two.step,b,z]

theorem twoX (p : Q → Instr Q) (e r : Q) (u : Bool → Q) (d : Bool)
    (a : p e=onX d r) (b : p r=.decX (u false) (u true)) (x y : Nat) :
    Two.step p (Two.step p ⟨e,x,y⟩) =
      ⟨u (decide (result x d=0)),result x d-1,y⟩ := by
  have h : Two.step p ⟨e,x,y⟩=⟨r,result x d,y⟩ := by
    cases d <;> by_cases z : x=0 <;> simp [Two.step,onX,a,z,result]
  rw [h]
  by_cases z : result x d=0 <;> simp [Two.step,b,z]

def decode (z : Row) (k l : Nat) (dest : Bool → Q) : Config Q :=
  let u := start (main z) k
  ⟨dest (signalled u l),residual u l,residual z k⟩

def addresses (p : Q → Instr Q) (entry next dest : Bool → Q) (r t : Q) :=
  (∀ d, p (entry d)=onY d r) ∧ p r=.decY (next false) (next true) ∧
  (∀ d, p (next d)=onX d t) ∧ p t=.decX (dest false) (dest true)

theorem Ready.four {z target : Row} {x y k l : Nat}
    (u : Ready z y k (tape x l target)) (v : y/2<4^k) (w : x/2<4^l)
    (p : Q → Instr Q) (entry nextLabel dest : Bool → Q) (r t : Q)
    (h : addresses p entry nextLabel dest r t) :
    rawInput z k=y ∧ rawInput (start (main z) k) l=x ∧
    decode z k l dest=iterateSource (Two.step p) (⟨entry (z 0),x,y⟩ : Config Q) 4 := by
  obtain ⟨a,_,b,_⟩ := u.read v
  obtain ⟨f,c,g⟩ := u.release v
  have yx : Ready (start (main z) k) x l target := ⟨f,g⟩
  obtain ⟨e,s,d,rw⟩ := yx.read w
  change start (main z) k 0=_ at c
  rw [c] at d s
  obtain ⟨d1,d2,d3,d4⟩ := h
  refine ⟨a,e,?_⟩
  simp only [iterateSource]
  rw [twoY p _ r nextLabel _ (d1 _) d2,twoX p _ t dest _ (d3 _) d4,
      decode,rw,d,b,s]

namespace Query

def pairRow (q : Query) (x y k l : Nat) (target : Row) :=
  q.port (q.initial y k (tape x l target))

theorem four (q : Query) (x y k l : Nat) (target : Row)
    (v : y/2<4^k) (w : x/2<4^l)
    (p : Q → Instr Q) (entry nextLabel dest : Bool → Q) (r t : Q)
    (h : addresses p entry nextLabel dest r t) :
    let z := q.pairRow x y k l target
    rawInput z k=y ∧ rawInput (start (main z) k) l=x ∧
    decode z k l dest=iterateSource (Two.step p) (⟨entry (!q.accept),x,y⟩ : Config Q) 4 := by
  obtain ⟨a,e⟩ := q.issued y k (tape x l target)
  have f := a.four v w p entry nextLabel dest r t h
  rw [e] at f
  exact f

end Query
end Rule30.Two.Renewal.Sign
