import Rule30.ForwardLoomAgeInput

/-! The later rank also splits, using width 21 and one
possible delayed contribution from the first frame. -/
namespace Rule30.ForwardLoom.Weights
open SparseTag (Bits token stream letters units closed)
open SparseTag.Duel (address payload terms size copies)
open Rotor.Front.Pair.Compass.Queue

def outputBase (N : Nat) :=
  2^(address N)*(2341+2^12*(series 21 1198374 (depth N)+2^(21*depth N)*1199396))
def outputShift (N m : Nat) := 2^(address N)*(2^12*(2^(21*(m+1))*14))
def outputBit (N : Nat) (b : Bool) :=
  2^(address N)*(if b then 2 else 2^12*(2^(21*depth N)*(2^21*1198388)))

private def U := token (some true)
private def D := token (some false)
private def E := token none
private def tail (b : Bool) := E++if b then [] else D

private theorem literal (m n : Nat) (b : Bool) :
    payload m n b=[b,false,false,false]++band U D (tail b) (m+1) n := by
  have r (k : Nat) : stream (letters (units k))=copies U k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (U++·) ih
  have a := r (m+1)
  have c := r n
  unfold stream letters at a c
  simp only [payload,stream,closed,letters,terms,SparseTag.body,List.map_append,List.map_cons,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,a,c,band,tail,D,E,
    List.append_assoc,List.cons_append,List.nil_append]

private theorem raised {u v x : Bits} {m n s p c : Nat}
    (l : 0<u.length) (len : v.length=u.length)
    (gap : body v+0=body u+s) (L : 3*u.length=p)
    (C : body u=c) :
    body (band u v x m n)=series p c (m+1+n)+2^(p*(m+1+n))*body x+2^(p*m)*s := by
  have g := measured x m n 0 s l len gap
  rw [L,C,Nat.mul_zero,Nat.add_zero] at g
  exact g

private theorem raisedBand (m n : Nat) (b : Bool) :
    body (band U D (tail b) (m+1) n)=
      series 21 1198374 (m+1+1+n)+2^(21*(m+1+1+n))*body (tail b)+2^(21*(m+1))*14 :=
  raised (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem low (a u v x z r y : Nat) :
    a+u*(z+x*(v+y)+r)+1=(a+1)+u*(z+x*v)+u*r+u*(x*y) := by
  simp only [Nat.mul_add]
  ac_rfl

private theorem high (a u v x z r : Nat) :
    (a+2)+u*(z+x*v+r)+1=(a+1)+u*(z+x*v)+u*r+2 := by
  simp only [Nat.mul_add]
  ac_rfl

private theorem pieces (b : Bool) (q x z r k w e d : Nat)
    (a : body [b,false,false,false]=if b then k+2 else k)
    (l : 2^(3*[b,false,false,false].length)=w)
    (t : body (tail b)=if b then e else e+d) :
    q*(body [b,false,false,false]+2^(3*[b,false,false,false].length)*
       (z+x*body (tail b)+r)+1)=
    q*((k+1)+w*(z+x*e))+q*(w*r)+q*(if b then 2 else w*(x*d)) := by
  rw [a,l,t,←Nat.mul_add q,←Nat.mul_add q]
  apply congrArg (q*·)
  cases b
  · exact low k w e x z r d
  exact high k w e x z r

theorem future (m n : Nat) (b : Bool) :
    launch (address (size m n)) (payload m n b)=
      outputBase (size m n)+outputShift (size m n) m+outputBit (size m n) b := by
  rw [formula,literal,append [b,false,false,false],raisedBand,
    outputBase,outputShift,outputBit,blocks]
  exact pieces b (2^(address (size m n))) (2^(21*(m+1+1+n)))
    (series 21 1198374 (m+1+1+n)) (2^(21*(m+1))*14)
    2340 (2^12) 1199396 (2^21*1198388) (by cases b <;> decide) rfl (by cases b <;> decide)

end Rule30.ForwardLoom.Weights
