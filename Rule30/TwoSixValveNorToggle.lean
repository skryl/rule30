import Rule30.TwoSixValveNor

/-!
Compare one receiver against A, B, and then the reference,
always taking the first positive return. The next tap is never
read by these instructions. Its physical XOR update records
whether the three control bits agreed.
-/
namespace Rule30.Two.Six.Valve.Nor
open Ray.Field (Board Calibrated)
open Track (Line Found)

def allSame (r x y : Bool) := (x == r) && (y == r)

theorem cost (r x y : Bool) :
    gap r x+gap x y+gap y r=if allSame r x y then 6 else 4 := by decide +revert

def Triple (s : Board) (z : Line) (i r x y a b : Nat) :=
  ∃ t u, Send s z i x a t ∧ Send s z i y t u ∧ Send s z i r u b

def equal (s : Board) (a r x y : Nat) :=
  allSame (cell s a r) (cell s a x) (cell s a y)

structure Toggled (s : Board) (i r x y a b : Nat) : Prop where
  time : b=a+2^i*(if equal s a r x y then 6 else 4)
  old : ∀ j, j≤i → cell s b j=cell s a j
  out : cell s b (i+1)=(cell s a (i+1) ^^ equal s a r x y)

variable {s : Board} {z : Line} {i r x y a b c n : Nat}

theorem triple (h : Calibrated s) (f : Found s n z) (w : i<n)
    (l : r<i) (u : x<i) (v : y<i) (a : Nat) : ∃ b, Triple s z i r x y a b := by
  obtain ⟨_,g⟩ := send h f w u a
  obtain ⟨_,k⟩ := send h f w v _
  obtain ⟨_,p⟩ := send h f w l _
  exact ⟨_,_,_,g,k,p⟩

theorem Triple.unique (e : Triple s z i r x y a b) (d : Triple s z i r x y a c) : b=c := by
  obtain ⟨_,_,p,q,t⟩ := e
  obtain ⟨_,_,p',q',t'⟩ := d
  rw [←p.unique p'] at q'
  rw [←q.unique q'] at t'
  exact t.unique t'

theorem Triple.toggle (h : Calibrated s) (f : Found s n z) (w : i<n)
    (l : r<i) (u : x<i) (v : y<i) (a0 : cell s a i=cell s a r)
    (e : Triple s z i r x y a b) : Toggled s i r x y a b := by
  obtain ⟨t,p,g,d,k⟩ := e
  have m := g.result h f w u
  have j := d.result h f w v
  have q := k.result h f w l
  have c : b=a+2^i*(if equal s a r x y then 6 else 4) := by
    rw [q.time,j.wire,j.old _ l,m.old _ l,m.old _ v,j.time,m.wire,m.old _ v,m.time,a0,
      equal,←cost,Nat.mul_add,Nat.mul_add]
    omega
  refine ⟨c,?_,by rw [c,response h]⟩
  intro z p
  rcases Nat.eq_or_lt_of_le p with rfl|r0
  · rw [q.wire,j.old _ l,m.old _ l,a0]
  rw [q.old _ r0,j.old _ r0,m.old _ r0]

theorem Toggled.toffoli (e : Toggled s i r x y a b) (t : cell s a r=true) :
    cell s b (i+1)=(cell s a (i+1) ^^ (cell s a x && cell s a y)) := by
  rw [e.out,equal,t,allSame];simp

end Rule30.Two.Six.Valve.Nor
