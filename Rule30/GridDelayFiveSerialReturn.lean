import Rule30.GridDelayFiveSerialGate

/-!
The high carry written at +236 is reused for the next raw high
reading at +547. All choices of the four operand bits occur on
the ordinary orbit with every finite pattern farther west.
-/
namespace Rule30.Grid.DelayWord.Five.Serial
open Ruler (frame)

theorem increment (m : Nat) :
    let x := tick m
    let y := tick (m+1)
    let d := x (-22)
    let p := x (-23)
    let z := x (-25)
    y (-22)=(!d) ∧ y (-23)=(p ^^ d) ∧ y (-25)=(z ^^ (d && p)) ∧
      high y=(high x ^^ (d && p && z)) := by
  have q : count (tick (m+1))=(count (tick m)+1)%16 := by
    rw [(read _).2.1,(read _).2.1]
    omega
  have e : ∀ d p z b d' p' z' b' : Bool,
      number d' p' z' b'=(number d p z b+1)%16 →
      d'=(!d) ∧ p'=(p ^^ d) ∧ z'=(z ^^ (d && p)) ∧ b'=(b ^^ (d && p && z)) :=
    by decide +kernel
  exact e _ _ _ _ _ _ _ _ q

theorem next_high (m : Nat) :
    let x := tick m
    frame x 547 (-29)=high (tick (m+1)) ∧
      high (tick (m+1))=(frame x 236 (-29) ^^ x (-22)) := by
  constructor
  · have h := (read (m+1)).2.2
    rw [tick,Nat.mul_succ,Ruler.add,←Ruler.add] at h
    unfold tick
    rw [Nat.mul_succ,Ruler.add]
    exact h
  rw [(increment m).2.2.2,(serial m).2.1,(serial m).1,middle]
  exact (show ∀ b d p z : Bool,(b ^^ (d && p && z))=
    (carry b d p (z ^^ (d && !p)) ^^ d) by decide) _ _ _ _

theorem reuse (m : Nat) (a : Bool) :
    let x := tick m
    let y := replace (frame x 236) (-29) a
    frame y 311 (-29)=(a ^^ x (-22)) := by
  let x := tick m
  let z := frame x 236
  have g : ∀ i> -29, replace z (-29) a i=z i := by
    intro i l
    rw [replace,if_neg (by omega)]
  have f := Ladder.toggle g 311
  rw [show replace z (-29) a (-29)=a by simp [replace]] at f
  unfold z x at f
  rw [←Ruler.add,show 236+311=547 by rfl,(next_high m).1,(next_high m).2] at f
  exact f.trans ((show ∀ a b d : Bool,(a ^^ (b ^^ d) ^^ b)=(a ^^ d) by decide) _ _ _)

def encode (d p z b : Bool) (w : Nat → Bool) (a : Nat) :=
  if a=0 then d else if a=1 then p else if a=2 then z else
  if a=3 then (b ^^ p ^^ z ^^ (p && !d && z)) else w (a-4)

theorem all_inputs (d p z b : Bool) (n : Nat) (w : Nat → Bool) :
    ∃ q<2^(n+4),∀ m,
      let x := tick (q+2^(n+4)*m)
      seen x ∧ x (-22)=d ∧ x (-23)=p ∧ x (-25)=z ∧ high x=b ∧
        ∀ j<n,x (tap (10+j))=w j := by
  obtain ⟨q,h,f⟩ := same_all 6 (n+4) (encode d p z b w)
  refine ⟨q,h,?_⟩
  intro m
  let k := q+2^(n+4)*m
  have a (j : Nat) (l : j<n+4) : tick k (tap (6+j))=encode d p z b w j := f m j l
  have d0 : tick k (-22)=d := by rw [←positions.1];exact a 0 (by omega)
  have p0 : tick k (-23)=p := by rw [←positions.2.1];exact a 1 (by omega)
  have z0 : tick k (-25)=z := by rw [←positions.2.2.1];exact a 2 (by omega)
  have b0 : tick k (-29)=(b ^^ p ^^ z ^^ (p && !d && z)) := by
    rw [←positions.2.2.2];exact a 3 (by omega)
  refine ⟨(marker (512*k)).mpr (by omega),d0,p0,z0,?_,?_⟩
  · change high (tick k)=b
    rw [high,(read _).1,b0,d0,p0,z0]
    exact (show ∀ b p z d : Bool,
      (b ^^ p ^^ z ^^ (p && !d && z) ^^ p ^^ z ^^ (p && !d && z))=b by decide) _ _ _ _
  intro j l
  rw [show 10+j=6+(j+4) by omega]
  simpa [encode] using a (j+4) (by omega)

end Rule30.Grid.DelayWord.Five.Serial
