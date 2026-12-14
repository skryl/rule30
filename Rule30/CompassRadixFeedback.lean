import Rule30.CompassRadixEdit

/-!
At consecutive active places in a descending chain the earlier
retained output is the later physical decision bit. This happens
with arbitrarily many links and at arbitrarily large addresses,
for every initial count and every finite program.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (gray)
open Ruler (frame)

theorem holds {w c b k : Nat} {p : Program} (a : 0<w) (h : link w p c b k)
    {i : Nat} (v : i≤b) :
    (gray (rank w p (c+1+i))).testBit (k+1)=
      (gray (rank w p (c+1))).testBit (k+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have z := h.2.2 i (by omega)
    rw [←Nat.add_assoc,(counter a p _).2,change,decide_eq_false (by omega),
      Bool.xor_false,ih (by omega)]

namespace Panel
variable (q : Panel)

theorem used {w c b k : Nat} {p : Program} (a : 0<w) (h : link w p c b k) :
    let n := rank w p c
    let v := rank w p (c+1)
    let r := rank w p (c+1+b)
    let y := q.atStage r k
    (gray n).testBit (k+1)=true ∧
      q.offset n (k+1)+q.sample (k+1) 1<q.markAt n (k+1) ∧
      q.markAt n (k+1)<q.span n v ∧
      q.display n (k+1)=(gray v).testBit (k+1) ∧
      frame (q.row v) (q.elapsed w p (c+1) b)=q.row r ∧
      HeadContact.Stops y q.source (q.distance k) ∧
      q.peer y k=q.display n (k+1) ∧ q.peer y k=false := by
  obtain ⟨u,e⟩ := counter a p c
  rw [h.1] at u e
  have g := (counter a p (c+1+b)).1
  rw [h.2.1] at g
  obtain ⟨_,_,s,t,_,d⟩ := q.physical u
  obtain ⟨l,m,_⟩ := q.physical g
  have f := holds a h (Nat.le_refl b)
  rw [g.1.2.2] at f
  rw [←e] at d t
  refine ⟨?_,s,t,d,(q.reaches a p (c+1) b).2.2,l,m.trans (f.trans d.symm),m⟩
  rw [e,change,decide_eq_true rfl,Bool.xor_true] at f
  exact (show ∀ x : Bool, false=(!x) → x=true by decide) _ f

theorem unbounded {w : Nat} (a : 0<w) (p : Program) (c limit : Nat) :
    ∃ r i, limit<r ∧ limit<q.elapsed w p c r ∧ limit<start w i ∧
      limit+1<size w p i ∧ chain w p i (c+r) ∧
      ∀ j<limit,
        let s := c+r+modulus w p i*j
        let k := start w i+(size w p i-j-2)
        let b := modulus w p i-1
        let n := rank w p s
        let v := rank w p (s+1+b)
        link w p s b k ∧ q.peer (q.atStage v k) k=q.display n (k+1) := by
  let i := p.length+limit+2
  obtain ⟨h,z⟩ := growing a (p:=p) (i:=i) (by unfold i;omega)
  obtain ⟨x,u,e⟩ := chains a p i (c+limit)
  have d : limit+1<size w p i := by unfold i at *;omega
  let r := x-c
  have f : limit<r := by unfold r;omega
  rw [show x=c+r by unfold r;omega] at e
  refine ⟨r,i,f,Nat.lt_of_lt_of_le f (q.reaches a p c r).1,by unfold i at *;omega,d,e,?_⟩
  intro j hj
  have v := connected e (j:=j) (by omega)
  exact ⟨v,(q.used a v).2.2.2.2.2.2.1⟩

end Panel
end Rule30.Rotor.Front.Pair.Compass.Radix
