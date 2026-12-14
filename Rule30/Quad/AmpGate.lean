import Rule30.Quad.WaveTrack
import Rule30.Toffoli
import Rule30.Locality

/-!
One packet writes exactly one of two literal data rays. The command
ray itself is the low bit of a short, flexible marker. All coordinates
here are right-moving rays, so j at tick t means site j+t.
-/
namespace Rule30.Quad.Amp
open Ruler Packet

structure Op where
  d : Bool
  e : Bool
  z : Bool
  deriving DecidableEq, Repr

def Op.pack (g : Op) : Nat :=
  (match g.d,g.e with
   | false,false => 256
   | false,true => 1280
   | true,false => 6182
   | true,true => 7846) + g.z.toNat

def Op.next (g : Op) (q : Bool) := g.e ^^ q ^^ g.z

def mark (m : Fin 3) (q : Bool) : Nat :=
  (if m.val=0 then 2 else if m.val=1 then 6 else 18)+q.toNat

def Port (x : Row) (j : Int) (q : Bool) := ∃ m : Fin 3, Has x j 5 (mark m q)

def At (x : Row) (j : Int) (g : Op) := Has x (j-14) 14 g.pack

structure Armed (x : Row) (j : Int) (q : Bool) (g : Op) : Prop where
  port : Port x j q
  data : At x j g

variable {x y : Row} {j : Int} {q u v : Bool} {g : Op}

theorem Port.bits (h : Port x j q) : x j=q ∧ x (j+1)=true := by
  obtain ⟨m,h⟩ := h
  have ok : (mark m q).testBit 0=q ∧ (mark m q).testBit 1=true :=
    (show ∀ m : Fin 3, ∀ q : Bool, (mark m q).testBit 0=q ∧ (mark m q).testBit 1=true by decide) m q
  rw [h _ (by decide),h _ (by decide)] at ok
  simpa using ok

theorem At.bits (h : At x j g) :
    x (j-1)=false ∧ x (j-2)=g.d ∧ x (j-3)=g.d ∧ x (j-4)=g.e ∧ x (j-14)=g.z := by
  have ok : g.pack.testBit 13=false ∧ g.pack.testBit 12=g.d ∧ g.pack.testBit 11=g.d ∧
      g.pack.testBit 10=g.e ∧ g.pack.testBit 0=g.z := by
    obtain ⟨d,e,z⟩ := g
    cases d <;> cases e <;> cases z <;> decide
  rw [h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)] at ok
  simpa only [show j-14+↑(13:Nat)=j-1 by omega,show j-14+↑(12:Nat)=j-2 by omega,
    show j-14+↑(11:Nat)=j-3 by omega,show j-14+↑(10:Nat)=j-4 by omega,
    show j-14+↑(0:Nat)=j-14 by omega] using ok

private theorem two (x : Row) (j : Int) :
    frame x 2 j=(x j ^^ ((x (j+1) == x (j+2)) && (x (j+3) || x (j+4)))) :=
  Toffoli.twice x j

/-- The next two-way write only requires a marker and four data rays. -/
structure Ready (x : Row) (j : Int) (q : Bool) (g : Op) : Prop where
  port : Port x j q
  gap : x (j-1)=false
  first : x (j-2)=g.d
  echo : x (j-3)=g.d
  second : x (j-4)=g.e

theorem Armed.ready (h : Armed x j q g) : Ready x j q g := by
  obtain ⟨a,b,c,d,_⟩ := h.data.bits
  exact ⟨h.port,a,b,c,d⟩

theorem Ready.write (h : Ready x j q g) :
    frame x 2 (j-2)=(g.d ^^ !q) ∧ frame x 2 (j-4)=(g.e ^^ q) := by
  obtain ⟨c,l⟩ := h.port.bits
  obtain ⟨_,a,b,d,e⟩ := h
  rw [two,two,show j-2+1=j-1 by omega,show j-2+2=j by omega,
      show j-2+3=j+1 by omega,show j-4+1=j-3 by omega,show j-4+2=j-2 by omega,
      show j-4+3=j-1 by omega,show j-4+4=j by omega,a,b,c,d,e,l]
  cases q <;> simp

theorem Armed.write (h : Armed x j q g) :
    frame x 2 (j-2)=(g.d ^^ !q) ∧ frame x 2 (j-4)=(g.e ^^ q) :=
  h.ready.write

/-- The first written member is used one tick later when it was selected.
The receiving ray is beside it. This also holds for a replacement value. -/
theorem Armed.readD (h : Armed x j false g) (gap : y (j-1)=frame x 2 (j-1)) :
    frame y 1 (j-3)=(y (j-3) ^^ y (j-2)) := by
  rw [Glider.Courier.tick,localRule,show j-3+1=j-2 by omega,show j-3+2=j-1 by omega,gap,
    two,show j-1+1=j by omega,show j-1+2=j+1 by omega,h.port.bits.1,h.port.bits.2,
    h.data.bits.1]
  simp

/-- On an interval at the writing phase, allow a flip of either data bit,
or both. No substitution is made in an ordinary Rule 30 run. -/
def Changes (x y : Row) (j : Int) (u v : Bool) (lo : Int) :=
  ∀ k, lo≤k → k≤j+2 → y k=(x k ^^ (if k=j-2 then u else if k=j-4 then v else false))

theorem unchanged (x : Row) (j lo : Int) : Changes x x j false false lo := by
  intro k _ _
  simp

theorem Armed.correct (h : Armed x j q g) (e : Changes (frame x 2) y j u v (j-14)) :
    y (j-2)=(g.d ^^ !q ^^ u) ∧ y (j-4)=(g.e ^^ q ^^ v) := by
  rw [e (j-2) (by omega) (by omega),e (j-4) (by omega) (by omega),h.write.1,h.write.2,
    if_neg (show j-4≠j-2 by omega)]
  simp

end Rule30.Quad.Amp
