import Rule30.DoubleTapeObstruction

/-! A three-bit signed update with two helper cells in each gap.
The twenty-cell program below the detector does not depend on when
the geometric endpoint arrives. -/
set_option Elab.async false

namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
open Ruler

def raw (a b c : Bool) := a.toNat+2*b.toNat+4*c.toNat
def read (x : Row) := raw (x 186) (x 183) (x 180)
def code (p a b c : Bool) :=
  (if p then 599190 else 605954)+64*a.toNat+8*b.toNat+c.toNat
def field (p a b c hit : Bool) :=
  code p a b c+2^20+(!hit).toNat*2^22+2^23
def delta (p hit : Bool) := if hit then (if p then 1 else 7) else 0

variable {x : Row} {p a b c hit : Bool}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private theorem table (p a b c hit : Bool) (i : Fin 32) :
    let z := evolve (field p a b c hit ||| (i.val <<< 24)) 11
    raw (z.testBit 6) (z.testBit 3) (z.testBit 0)=(raw a b c+delta p hit)%8 := by
  cases p <;> cases a <;> cases b <;> cases c <;> cases hit <;> decide +revert +kernel

private def five (x : Row) :=
  (x 204).toNat+2*(x 205).toNat+4*(x 206).toNat+8*(x 207).toNat+16*(x 208).toNat

private theorem fiveBits (x : Row) : five x<32 ∧
    ∀ i : Nat, i<5 → x (204+i)=(five x).testBit i := by
  have all (a b c d e : Bool) :
      let z := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat
      z<32 ∧ a=z.testBit 0 ∧ b=z.testBit 1 ∧ c=z.testBit 2 ∧
        d=z.testBit 3 ∧ e=z.testBit 4 := by decide +revert +kernel
  obtain ⟨lt,a,b,c,d,e⟩ := all (x 204) (x 205) (x 206) (x 207) (x 208)
  refine ⟨lt,?_⟩
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with
    rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  exact e

theorem initial (h : Fits x 180 20 (code p a b c)) : read x=raw a b c := by
  have test (p a b c : Bool) :
      raw ((code p a b c).testBit 6) ((code p a b c).testBit 3)
        ((code p a b c).testBit 0)=raw a b c := by decide +revert +kernel
  change raw (x (180+↑(6:Nat))) (x (180+↑(3:Nat))) (x (180+↑(0:Nat)))=_
  rw [h _ (by decide),h _ (by decide),h _ (by decide)]
  exact test _ _ _ _

theorem gate (h : Fits x 180 20 (code p a b c)) (f : x 200=true)
    (g : x 201=false) (q : x 202=(!hit)) (r : x 203=true) :
    frame x 1 200=hit ∧ read (frame x 11)=(read x+delta p hit)%8 := by
  have fit : Fits x 180 24 (field p a b c hit) := by
    have low (p a b c d : Bool) (i : Fin 20) :
        (code p a b c).testBit i.val=(field p a b c d).testBit i.val := by
      decide +revert +kernel
    have high (p a b c d : Bool) :
        (field p a b c d).testBit 20=true ∧ (field p a b c d).testBit 21=false ∧
        (field p a b c d).testBit 22=(!d) ∧ (field p a b c d).testBit 23=true := by
      decide +revert +kernel
    intro i hi
    by_cases small : i<20
    · exact (h i small).trans (low _ _ _ _ _ ⟨i,small⟩)
    obtain ⟨u,v,w,z⟩ := high p a b c hit
    rcases (show i=20 ∨ i=21 ∨ i=22 ∨ i=23 by omega) with rfl|rfl|rfl|rfl
    · exact f.trans u.symm
    · exact g.trans v.symm
    · exact q.trans w.symm
    exact r.trans z.symm
  let w := field p a b c hit ||| (five x <<< 24)
  let y : Row := fun j => w.testBit (j-180).toNat
  have packed : Packed y 180 w := by
    intro i
    unfold y
    rw [show (180+(i:Int)-180).toNat=i by omega]
  obtain ⟨low,done⟩ := fiveBits x
  have equal (j : Int) (lo : 180≤j) (hi : j<209) : x j=y j := by
    let i := (j-180).toNat
    change x j=w.testBit i
    rw [show w=field p a b c hit ||| (five x <<< 24) by rfl,
      Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases small : i<24
    · rw [decide_eq_false (by omega : ¬24≤i),Bool.false_and,Bool.or_false]
      have e := fit i small
      rwa [show (180:Int)+i=j by unfold i;omega] at e
    have bound : field p a b c hit<2^24 := by
      cases p <;> cases a <;> cases b <;> cases c <;> cases hit <;> decide
    have big : field p a b c hit<2^i :=
      Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))
    rw [decide_eq_true (by omega : 24≤i),Bool.true_and,Nat.testBit_lt_two_pow big,
      Bool.false_or]
    have e := done (i-24) (by unfold i;omega)
    rwa [show (204:Int)+↑(i-24:Nat)=j by unfold i;omega] at e
  have get (i : Nat) (hi : i<7) :
      frame x 11 (180+i)=(evolve w 11).testBit i :=
    (show frame x 11 (180+i)=frame y 11 (180+i) from
      light_cone (fun j lo hi => equal j (by omega) (by omega))).trans (packed.after _ _)
  constructor
  · rw [tick,f,show (200:Int)+1=201 by decide,show (200:Int)+2=202 by decide,g,q]
    cases hit <;> decide
  rw [initial h]
  change raw (frame x 11 (180+↑(6:Nat))) (frame x 11 (180+↑(3:Nat)))
    (frame x 11 (180+↑(0:Nat)))=_
  rw [get _ (by decide),get _ (by decide),get _ (by decide)]
  exact table p a b c hit ⟨five x,low⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
