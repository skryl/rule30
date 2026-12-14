import Rule30.CompassDuetRoute

/-!
Six successive events per comparison. The XOR header writes the
first low record, an upper record, then the second low record.
The peer header writes the upper record, the second low record,
then the first. The following three commands agree.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)

def order (b : Bool) (p : Program) (x : Nat) : Nat → Nat
  | 0 => baseAt p x+2
  | 1 => if b then baseAt p (x+1)+5 else baseAt p x+3
  | 2 => if b then baseAt p (x+1)+6 else baseAt p (x+1)+4
  | 3 => baseAt p (x+1)+7
  | 4 => baseAt p (x+2)
  | 5 => baseAt p (x+2)+1
  | _ => baseAt p (x+2)+2

namespace Panel
variable (q : Panel)

theorem fastOrder (m : q.mode=false) {p : Program} {x : Nat}
    (h : (upper p x).testBit 0=false) :
    let a := baseAt p x
    let b := baseAt p (x+1)
    let c := baseAt p (x+2)
    q.fires (a+2) (a+3) ∧ q.fires (a+3) (b+4) ∧ q.fires (b+4) (b+7) ∧
      q.fires (b+7) c ∧ q.fires c (c+1) ∧ q.fires (c+1) (c+2) := by
  obtain ⟨u,v,_,z,_,g⟩ := route h
  have a := even (n:=baseAt p x+2) (by unfold baseAt;omega)
  have b := even (n:=baseAt p (x+1)+4) (by unfold baseAt;omega)
  have c := even (n:=baseAt p (x+2)) (by unfold baseAt;omega)
  have f : baseAt p x+2<baseAt p (x+1)+4 := by
    have t := Radix.strict u
    unfold baseAt at *;omega
  have w : Radix.moves 2 (baseAt p x+3) (baseAt p (x+1)+4) :=
    nested a u f
  exact ⟨q.shortAt a (by rw [q.xor m a];exact second _ 2 (by decide)),
    q.standard w (.inl (odd (by unfold baseAt;omega))),
    q.longAt b (even (n:=baseAt p (x+1)+6) (by unfold baseAt;omega)) v
      (by rw [q.xor m b];exact second _ 4 (by decide)),
    q.standard z (.inl (odd (by unfold baseAt;omega))),
    q.shortAt c (by rw [q.xor m c];exact second _ 0 (by decide)),
    q.standard g (.inl (odd (by unfold baseAt;omega)))⟩

theorem certified {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    {i : Nat} (u : i<6) :
    q.fires (order q.mode p x i) (order q.mode p x (i+1)) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  cases m : q.mode
  · obtain ⟨a,b,c,d,f,g⟩ := q.fastOrder m h
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
    · exact f
    exact g
  obtain ⟨a,b,c,d,f,g⟩ := route h
  apply q.standard _ (.inr m)
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact f
  exact g

end Panel
end Rule30.Rotor.Front.Pair.Compass.Duet
