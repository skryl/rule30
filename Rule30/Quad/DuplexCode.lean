import Rule30.Quad.AmpMemory

/-!
Two consecutive writes to the same data pair. At tick two the
literal D ray is complemented. The same ray holds that result at
tick eleven. A command then addresses one of D and E. All sixteen
Boolean tables are available for the next command.
-/
namespace Rule30.Quad.Duplex
open Ruler Packet Plan.Packed

abbrev Gate := Fin 16

structure Op where
  f : Gate
  d : Bool
  deriving DecidableEq, Repr

def eval (f : Gate) (d q : Bool) := f.val.testBit (2*d.toNat+q.toNat)

structure Code where
  bias : Bool
  e : Bool
  mid0 : Nat
  mid1 : Nat
  start0 : Nat
  start1 : Nat
  bridge : Nat

/-- A code row supplies the output polarity, the initial second
operand and the five eighteen-bit words for the two phases. -/
def code (f : Gate) : Code := match f.val with
  | 0 => ⟨false,false,8306,111730,113123,13333,79336⟩
  | 1 => ⟨false,false,15502,109198,106923,8619,68320⟩
  | 2 => ⟨false,false,15626,109386,106497,8193,258869⟩
  | 3 => ⟨false,true,32030,128286,118261,25589,261769⟩
  | 4 => ⟨false,true,21150,122270,123771,21883,72329⟩
  | 5 => ⟨true,false,378,103050,99107,7160,177337⟩
  | 6 => ⟨false,false,8318,111742,113129,13337,113129⟩
  | 7 => ⟨false,false,5498,99706,105401,3001,177970⟩
  | 8 => ⟨false,false,11614,114014,110849,15550,86341⟩
  | 9 => ⟨false,false,8302,111726,113145,13316,224534⟩
  | 10 => ⟨false,false,378,103050,99107,7160,177970⟩
  | 11 => ⟨true,true,21150,122270,123771,21883,72040⟩
  | 12 => ⟨false,false,13594,108314,109263,10959,213739⟩
  | 13 => ⟨false,false,15662,109422,106544,8240,72329⟩
  | 14 => ⟨true,false,15502,109198,106923,8619,67667⟩
  | _ => ⟨false,false,2850,105698,102199,5943,170146⟩

def base (b : Bool) : Nat := if b then 8894 else 8318

def beginWord (f : Gate) (d : Bool) := if d then (code f).start1 else (code f).start0

def middle (f : Gate) (d : Bool) := if d then (code f).mid1 else (code f).mid0

def control (q : Bool) := 2+q.toNat

def header (m : Nat) (q : Bool) := join 1 18 m (control q)

def Header (x : Row) (j : Int) (m : Nat) (q : Bool) := Has x j 20 (header m q)

def At (x : Row) (j : Int) (a : Nat) := Has x (j-18) 18 a

def Active (x : Row) (j : Int) (f : Gate) (d q : Bool) :=
  Has x (j-18) 20 (header (middle f d) q)

structure First (x : Row) (j : Int) (b : Bool) (f : Gate) (d q : Bool) : Prop where
  upper : Header x j (base b) (q ^^ b)
  lower : At x j (beginWord f d)

structure Second (x : Row) (j : Int) (f : Gate) (d q : Bool) : Prop where
  upper : Active x j f d q
  lower : At x (j-18) (code f).bridge

variable {x : Row} {j : Int} {f : Gate} {d q b : Bool} {m : Nat}

theorem Header.split (h : Header x j m q) :
    Has x j 18 m ∧ Has x (j+18) 2 (control q) :=
  Has.split (n:=18) (m:=2) h

theorem Header.bits (h : Header x j m q) : x (j+18)=q ∧ x (j+19)=true := by
  have a := h.split.2 0 (by decide)
  have c := h.split.2 1 (by decide)
  have ok : (control q).testBit 0=q ∧ (control q).testBit 1=true :=
    (show ∀ q, (control q).testBit 0=q ∧ (control q).testBit 1=true by decide) q
  rw [a,c,show j+18+↑(0:Nat)=j+18 by omega,show j+18+↑(1:Nat)=j+19 by omega] at ok
  exact ok

theorem Active.bits (h : Active x j f d q) : x j=q ∧ x (j+1)=true := by
  have b := Header.bits (j:=j-18) (m:=middle f d) (q:=q) h
  rwa [show j-18+18=j by omega,show j-18+19=j+1 by omega] at b

private def Fields (a : Nat) (d e : Bool) :=
  a.testBit 17=false ∧ a.testBit 16=d ∧ a.testBit 15=d ∧ a.testBit 14=e

private theorem fields (f : Gate) (d : Bool) :
    Fields (beginWord f d) (!d) (code f).e ∧ Fields (middle f d) d (code f).e := by
  unfold Fields
  decide +revert +kernel

private theorem raw {e : Bool} (h : At x j m) (ok : Fields m d e) :
    x (j-1)=false ∧ x (j-2)=d ∧ x (j-3)=d ∧ x (j-4)=e := by
  unfold Fields at ok
  rw [h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)] at ok
  rw [show j-18+↑(17:Nat)=j-1 by omega,show j-18+↑(16:Nat)=j-2 by omega,
    show j-18+↑(15:Nat)=j-3 by omega,show j-18+↑(14:Nat)=j-4 by omega] at ok
  exact ok

theorem First.data (h : First x j b f d q) :
    x (j-1)=false ∧ x (j-2)=(!d) ∧ x (j-3)=(!d) ∧ x (j-4)=(code f).e :=
  raw h.lower (fields _ _).1

theorem Active.data (h : Active x j f d q) :
    x (j-1)=false ∧ x (j-2)=d ∧ x (j-3)=d ∧ x (j-4)=(code f).e :=
  raw (Has.split (n:=18) (m:=2) (a:=middle f d) (b:=control q) h).1 (fields _ _).2

private theorem two (x : Row) (j : Int) :
    frame x 2 j=(x j ^^ ((x (j+1) == x (j+2)) && (x (j+3) || x (j+4)))) :=
  Toffoli.twice x j

private theorem write {e : Bool}
    (h : x (j-1)=false ∧ x (j-2)=d ∧ x (j-3)=d ∧ x (j-4)=e)
    (a : x j=q ∧ x (j+1)=true) :
    frame x 2 (j-2)=(d ^^ !q) ∧ frame x 2 (j-4)=(e ^^ q) := by
  rw [two,two,show j-2+1=j-1 by omega,show j-2+2=j by omega,
    show j-2+3=j+1 by omega,show j-4+1=j-3 by omega,show j-4+2=j-2 by omega,
    show j-4+3=j-1 by omega,show j-4+4=j by omega,a.1,a.2,h.1,h.2.1,h.2.2.1,h.2.2.2]
  cases q <;> simp

theorem First.write (h : First x j b f d q) :
    frame x 2 (j-2)=d ∧ frame x 2 (j-4)=(code f).e := by
  have p : x j=false ∧ x (j+1)=true := by
    have a := h.upper.split.1
    have z : (base b).testBit 0=false ∧ (base b).testBit 1=true :=
      (show ∀ b, (base b).testBit 0=false ∧ (base b).testBit 1=true by decide) b
    rw [a _ (by decide),a _ (by decide)] at z
    simpa using z
  simpa using Duplex.write h.data p

theorem Active.write (h : Active x j f d q) :
    frame x 2 (j-2)=(d ^^ !q) ∧ frame x 2 (j-4)=((code f).e ^^ q) :=
  Duplex.write h.data h.bits

end Rule30.Quad.Duplex
