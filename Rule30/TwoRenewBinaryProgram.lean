import Rule30.TwoRenewBinaryCausal
import Rule30.TwoRenewSignFour

/-!
Decode four ordinary instructions on actual unshifted values.
After an edit of a written Y bit, the configuration is exactly the
four-step result for the corresponding alternative initial Y.
-/
namespace Rule30.Two.Renewal.Binary
open Sign (Query addresses twoY twoX)

variable {Q : Type} (p : Q → Instr Q) (entry nextLabel dest : Bool → Q)
  (r t : Q) (h : addresses p entry nextLabel dest r t)

def decode (dest : Bool → Q) (y : Nat) (x : Row) (k : Nat) : Config Q :=
  ⟨dest (zero x k),value x k-1,y-1⟩

include h

private theorem four {x : Operand} {y n : Nat} {s : Row} {c : Bool}
    (a : n=result y c) (b : Reads x s (decide (result y c=0))) :
    decode dest n s x.high.length=
      iterateSource (Two.step p) (⟨entry c,x.num,y⟩ : Config Q) 4 := by
  obtain ⟨d1,d2,d3,d4⟩ := h
  simp only [iterateSource]
  rw [twoY p _ r nextLabel _ (d1 _) d2,twoX p _ t dest _ (d3 _) d4,
    decode,b.2.2,b.2.1,a]
  rfl

theorem program (q : Query) (x y : Operand) :
    let a := deck q x
    let n := value (a.port y.low y.high) y.high.length
    decode dest n (bank a y.low y.high) x.high.length=
      iterateSource (Two.step p) (⟨entry (!q.accept),x.num,y.num⟩ : Config Q) 4 := by
  obtain ⟨u,v⟩ := pair q x y
  rw [u.2.2,u.2.1] at v
  exact four p entry nextLabel dest r t h u.2.1 v

theorem revised_program (q : Query) (x : Operand) (u : Word) (d : Bool) (v : Word)
    {c : Bool} (e : (!q.accept)=c) :
    let a := deck q x
    let w := u++d::v
    let n := newWord (a.port c w) u.length v.length
    decode dest n (rerouted a c w u.length) x.high.length=
      iterateSource (Two.step p) (⟨entry c,x.num,amount c (patched u d v)⟩ : Config Q) 4 := by
  have o := valid_pair q x
  rw [e] at o
  exact four p entry nextLabel dest r t h (o.active c (u++d::v)).written
    (alternate q x u d v e)

end Rule30.Two.Renewal.Binary
