import Rule30.DoubleRelayBobbinTrackQuadrants

/-! Exact high invocations during the first two literal generations.
Index i contributes at 8*i+b and then 8*length+12*i+2+b. The second
invocation depends on the parity of i, including phases six and seven
whose appendants are empty. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem fires_of_bit {p : CTS.Program} {x : CTS.Config p} {i : Nat}
    (h : x.tape[i]?=some true) : Fires x ((x.phase.val+i)%p.size) i := by
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp h
  have e := Code.passBy (p:=p) x.phase (x.tape.take i) (x.tape.drop i)
  rw [List.take_append_drop,List.length_take_of_le (Nat.le_of_lt l)] at e
  have z : (x.tape.drop i).head?=some true := by rw [List.head?_drop,h]
  unfold Fires Active
  rw [e]
  refine ⟨rfl,?_⟩
  change (x.tape.drop i++_).head?=_
  cases g : x.tape.drop i <;> rw [g] at z <;> first | contradiction | exact z

theorem Fires.shift {p : CTS.Program} {x y : CTS.Config p} {i k t : Nat}
    (g : Fires y i t) (e : iterateSource CTS.next x k=y) : Fires x i (k+t) := by
  rw [Fires,Code.plus,e];exact g

namespace Shape

variable {b : Bool} {w : Word} {i : Nat}

theorem first_high (h : w[i]?=some b) :
    (Weave.input w)[8*i+b.toNat]?=some true := by
  induction w generalizing i with
  | nil => simp at h
  | cons a w ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj (show some a=some b from h)
      cases a <;> rfl
    | succ i =>
      rw [Weave.input,List.flatMap_cons,List.getElem?_append_right
        (by rw [Nat.mul_succ,show (Weave.letter a).length=8 by cases a <;> rfl];omega),
        show (Weave.letter a).length=8 by cases a <;> rfl,
        show 8*(i+1)+b.toNat-8=8*i+b.toNat by omega]
      exact ih h

theorem first_fires (P : Word) (q : Bool) (h : w[i]?=some b) :
    Fires (Weave.start (machine P).compile (q,w)) (4*q.toNat+b.toNat) (8*i+b.toNat) := by
  have g := fires_of_bit (x:=Weave.start (machine P).compile (q,w)) (first_high h)
  have e : ((Weave.slot q).val+(8*i+b.toNat))%8=4*q.toNat+b.toNat := by
    cases q <;> cases b <;> simp [Weave.slot] <;> omega
  rw [←e]
  exact g

private def pair (b : Bool) := bit b++[false,false,false,false]

private theorem middle (P w : Word) :
    Weave.middle (Weave.stream (machine P).compile (false,w))=w.flatMap pair := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [Weave.middle,Weave.stream,List.flatMap_cons,List.flatMap_append] at ih ⊢
    rw [ih]
    cases b <;> rfl

theorem middle_high (P : Word) (h : w[i]?=some b) :
    (Weave.middle (Weave.stream (machine P).compile (false,w)))[12*i+2+b.toNat]?=
      some true := by
  rw [middle]
  induction w generalizing i with
  | nil => simp at h
  | cons a w ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj (show some a=some b from h)
      cases a <;> rfl
    | succ i =>
      have l : (pair a).length=12 := rfl
      rw [List.flatMap_cons,List.getElem?_append_right (by rw [l];omega),l,
        show 12*(i+1)+2+b.toNat-12=12*i+2+b.toNat by omega]
      exact ih h

theorem second_fires (P : Word) (h : w[i]?=some b) :
    Fires (launch P w) (4*(i%2)+2+b.toNat) (8*w.length+(12*i+2+b.toNat)) := by
  apply Fires.shift _ (Weave.middleAt (machine P).compile (false,w))
  have e : (0+(12*i+2+b.toNat))%8=4*(i%2)+2+b.toNat := by
    cases b <;> simp <;> omega
  rw [←e]
  exact fires_of_bit (x:=Weave.pivot (machine P).compile false
    (Weave.stream (machine P).compile (false,w))) (middle_high P h)

theorem early (P : Word) (u : Both w) (j : Nat) (z : j<8) (f : j≠4) (g : j≠5) :
    ∃t,Fires (launch P w) j t := by
  obtain ⟨a,i,e⟩ := u false 0 (by decide)
  obtain ⟨b,k,d⟩ := u true 0 (by decide)
  obtain ⟨c,l,y⟩ := u false 1 (by decide)
  obtain ⟨r,q,w'⟩ := u true 1 (by decide)
  have v : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=6 ∨ j=7 := by omega
  rcases v with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,first_fires P false e⟩
  · exact ⟨_,first_fires P false d⟩
  · have h := second_fires P e;rw [i] at h;exact ⟨_,h⟩
  · have h := second_fires P d;rw [k] at h;exact ⟨_,h⟩
  · have h := second_fires P y;rw [l] at h;exact ⟨_,h⟩
  · have h := second_fires P w';rw [q] at h;exact ⟨_,h⟩

end Shape
end Rule30.DoubleRelay.Bobbin.Track
