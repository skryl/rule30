import Rule30.Quad.DuplexSeed

/-!
Separate intervention test. At tick two the two replacements are
sixteen rays apart. The third optional replacement is the second
write to E at tick thirteen. There is no further intervention.
-/
namespace Rule30.Quad.Duplex
open Ruler

def change (x : Row) (j : Int) (u v : Bool) : Row := fun k =>
  x k ^^ (if k=j-2 then u else if k=j+14 then v else false)

def early (x : Row) (j : Int) (u v : Bool) := change (frame x 2) j u v

def finalWrite (x : Row) (j : Int) (u v r : Bool) :=
  change (frame (early x j u v) 11) (j-18) false r

theorem no_change (x : Row) (j : Int) : change x j false false=x := by
  funext k
  simp [change]

theorem normal (x : Row) (j : Int) :
    finalWrite x j false false false=frame x 13 := by
  rw [finalWrite,no_change,early,no_change,←add]

variable {x : Row} {j : Int} {b d q u v : Bool} {f : Gate} {w : List Op}

theorem First.incoming (h : First x j b f d q) : frame x 2 (j+14)=(q ^^ b) := by
  have r := h.upper.split.1
  have a : (base b).testBit 14=false ∧ (base b).testBit 15=false ∧
      (base b).testBit 16=false ∧ (base b).testBit 17=false :=
    (show ∀ c,(base c).testBit 14=false ∧ (base c).testBit 15=false ∧
      (base c).testBit 16=false ∧ (base c).testBit 17=false by decide) b
  rw [r _ (by decide),r _ (by decide),r _ (by decide),r _ (by decide)] at a
  rw [frame,show j+14+↑(2:Nat)=j+14+2 by omega,Toffoli.twice,
    show j+14+1=j+↑(15:Nat) by omega,show j+14+2=j+↑(16:Nat) by omega,
    show j+14+3=j+↑(17:Nat) by omega,show j+14+4=j+18 by omega,
    h.upper.bits.1,a.2.1,a.2.2.1,a.2.2.2]
  rw [show j+14=j+↑(14:Nat) by rfl,a.1]
  simp

theorem Machine.changed (h : Machine x j b q w) (u v : Bool) :
    Hub (frame (early x j u v) 9) j ((head w).d ^^ u) (q ^^ v) w :=
  h.substitute (fun _ _ _ _ => rfl)

theorem Machine.resume (h : Machine x j b q w) (u v r : Bool) :
    Machine (frame (finalWrite x j u v r) 9) (j-36) (code (head w).f).bias
      (eval (head w).f ((head w).d ^^ u) (q ^^ v ^^ r)) (w.drop 1) := by
  have c := h.changed u v
  apply c.substitute
  intro lo k _ _
  rw [←add]
  rfl

/-- The operand that was complemented at tick two is still present
at the second launch. The next command is computed from the two
actual written cells, even under the three independent replacements. -/
theorem Machine.response (h : Machine x j b q w) (u v r : Bool) :
    let y := early x j u v
    let z := finalWrite x j u v r
    let e := (code (head w).f).e
    let D := y (j-2)
    let Q := frame y 9 j
    let E := z (j-4)
    D=((head w).d ^^ u) ∧ y (j+14)=(q ^^ b ^^ v) ∧
    frame y 9 (j-2)=D ∧ frame y 9 (j-4)=e ∧ Q=(q ^^ v) ∧
    z (j-2)=(D ^^ !Q) ∧ E=(e ^^ Q ^^ r) ∧
    frame z 20 (j-36)=eval (head w).f D (E ^^ e) := by
  have a := h.changed u v
  have p : early x j u v (j-2)=((head w).d ^^ u) := by rw [early,change,if_pos rfl,h.first.write.1]
  have t : early x j u v (j+14)=(q ^^ b ^^ v) := by
    rw [early,change,if_neg (by omega),if_pos rfl,h.first.incoming]
  have g := a.active.write
  rw [←add] at g
  have w1 : finalWrite x j u v r (j-2)=(((head w).d ^^ u) ^^ !(q ^^ v)) := by
    rw [finalWrite,change,if_neg (by omega),if_neg (by omega),Bool.xor_false]
    exact g.1
  have w2 : finalWrite x j u v r (j-4)=((code (head w).f).e ^^ (q ^^ v) ^^ r) := by
    rw [finalWrite,change,if_neg (by omega),if_pos (by omega)]
    exact congrArg (fun b => b ^^ r) g.2
  have c := (h.resume u v r).wait.active.bits.1
  rw [←add] at c
  dsimp only
  rw [p,t,a.active.bits.1,w1,w2]
  refine ⟨rfl,rfl,a.active.data.2.1,a.active.data.2.2.2,rfl,rfl,rfl,?_⟩
  rw [show ((code (head w).f).e ^^ (q ^^ v) ^^ r ^^ (code (head w).f).e)=(q ^^ v ^^ r) by
    simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]]
  exact c

end Rule30.Quad.Duplex
