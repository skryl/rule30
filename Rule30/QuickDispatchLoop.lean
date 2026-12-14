import Rule30.QuickColumns

/-!
At each selected command, both next inputs equal the answer, even
with an arbitrary suffix. On commands with second operand one this
persists under either diagnostic value at the latch.
-/
namespace Rule30.Quick.Dispatch
open Return (Safe resume)
open Pace (firstBit secondBit)

def payload : Bool → Bool → Nat
  | false,false => 0xd0
  | true,false => 0xb4
  | false,true => 0x78
  | true,true => 0x1c

def result (q v : Bool) := if q then v else true
def write (x : Nat) (q v : Bool) := if q then capture (sweep x 3) v else sweep x 3

def Facts (x : Nat) (p q v : Bool) : Prop :=
  let z := write x q v
  let b := result q v
  let y := Pace.enter (resume z)
  (q=true → (sweep x 3).testBit 1=(!p)) ∧
  Safe z ∧ enable (resume z)=b ∧ firstBit y=b ∧ secondBit y=b

namespace Check
open Columns

abbrev Case (p q v : Bool) :=
  let a := Columns.sweep (Columns.start (payload p q)) 3
  let z := if q then Columns.write v a else a
  let u := Columns.half z 3
  let y := Columns.half z 4
  let b := result q v
  let n := Columns.sweep (if b then y else Columns.sweep y 8) 1
  1<a.length ∧ (q=true → read a 1=fill (!p)) ∧
  0<u.length ∧ read u 0=fill false ∧
  2<y.length ∧ read y 0=fill b ∧ read y 1=fill b ∧ (b=false → read y 2=fill false) ∧
  3<n.length ∧ read n 2=fill b ∧ read n 3=fill b

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem verified : ∀ p q v : Bool, Case p q v := by decide +kernel

end Check

variable {x : Nat} {p q : Bool}

theorem facts (e : Agree x (payload p q) 8) (v : Bool) : Facts x p q v := by
  let k := Columns.lane x
  have u := Columns.valid x
  let a := Columns.sweep (Columns.start (payload p q)) 3
  let z := if q then Columns.write v a else a
  let y := Columns.half z 4
  let b := result q v
  let n := Columns.sweep (if b then y else Columns.sweep y 8) 1
  obtain ⟨la,aa,lu,uu,ly,yy,y1,y2,ln,nn,n3⟩ := Check.verified p q v
  have h : Columns.Holds (sweep x 3) k a := (Columns.load _ e).sweep u 3
  have m : Columns.Holds (write x q v) k z := by
    unfold z write
    split
    · exact h.write u _
    exact h
  have r : Columns.Holds (resume (write x q v)) k y := m.half u 4
  have w : enable (resume (write x q v))=b := r.value u (Nat.lt_trans (by decide : 0<2) ly) yy
  have t : Columns.Holds (Pace.enter (resume (write x q v))) k
      (if b then y else Columns.sweep y 8) := by
    rw [Pace.enter,w]
    split
    · exact r
    exact r.sweep u 8
  have s := t.sweep u 1
  have l1 : 1<y.length := Nat.lt_trans (by decide : 1<2) ly
  have l2 : 2<n.length := Nat.lt_trans (by decide : 2<3) ln
  refine ⟨fun g => h.value u la (aa g),⟨(m.half u 3).value u lu uu,?_,?_⟩,
    w,s.value u l2 nn,s.value u ln n3⟩
  · exact (r.value u l1 y1).trans w.symm
  intro d
  exact r.value u ly (y2 (w.symm.trans d))

theorem bits (r : Ready x) (m : (label p q).fires (Pace.input x)) :
    Agree (sweep x 1) (payload p q) 8 := by
  obtain ⟨s,b,c⟩ := (recognize r p q).mp m
  have h := Pace.read (issue r s)
  obtain ⟨f,g,w⟩ := h
  rw [Pace.fires] at f
  have f1 := f.2
  have v := ((Issue.fires _ _ _).mp ((fires _ _ _).mp m).1).1.2
  obtain ⟨_,j,k,l⟩ := (fires _ _ _).mp m
  unfold Pace.input at v j k l
  rw [r.partial 1 (by decide)] at f1 g v j k l
  have z : (sweep x 1).testBit 0=false := f1
  have u : (sweep x 1).testBit 1=false := g
  have a : (sweep x 1).testBit 4=true := v
  have d : (sweep x 1).testBit 5=(p ^^ q) := j
  have e : (sweep x 1).testBit 6=(!p) := k
  have i : (sweep x 1).testBit 7=(!q) := l
  intro n hn
  unfold firstBit at b
  unfold secondBit at c
  match n with
  | 0 => rw [z];cases p <;> cases q <;> rfl
  | 1 => rw [u];cases p <;> cases q <;> rfl
  | 2 => rw [b];cases p <;> cases q <;> rfl
  | 3 => rw [c];cases p <;> cases q <;> rfl
  | 4 => rw [a];cases p <;> cases q <;> rfl
  | 5 => rw [d];cases p <;> cases q <;> rfl
  | 6 => rw [e];cases p <;> cases q <;> rfl
  | 7 => rw [i];cases p <;> cases q <;> rfl
  | _+8 => omega

end Rule30.Quick.Dispatch
