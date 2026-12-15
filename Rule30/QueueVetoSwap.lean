import Rule30.QueueVetoWitness
import Rule30.Cascade

/-! A two-cell exchange defeats any fixed clock on the moving orbit.
The arithmetic works for every fixed-width, order-preserving packet
code with independent contributions to the initial age. -/
namespace Rule30.QueueVeto
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (initial next Config)
open Siren (after)
open Plan (Target)

structure Places (code : Word → Nat) where
  gain : Nat → Nat
  higher : ∀ i j, i<j → gain i<gain j
  changeBit : ∀ u v : Word, code (u++true::v)=code (u++false::v)+gain u.length

def left (r : Nat) := pre++gap r
def middle (s : Nat) : Word := [true,false,false,false]++gap s
def right : Word := [false,true,false,false]

theorem splitAt (r s : Nat) (b : Bool) :
    tape r s b=left r++[!b]++middle s++[b]++right := by
  simp [tape,left,middle,right,tailBit,firstBit,row,List.append_assoc]

variable {code : Word → Nat} (c : Places code)

def place (r : Nat) := 15+5*r

theorem exchange (r s : Nat) :
    code (tape r s false)+c.gain (place (r+s+1))=
    code (tape r s true)+c.gain (place r) := by
  have u := c.changeBit (left r) (middle s++false::right)
  have v := c.changeBit (left r++[false]++middle s) right
  have a : (left r).length=place r := by
    simp [left,pre,gap,firstBit,row,place];omega
  have b : (left r++[false]++middle s).length=place (r+s+1) := by
    simp [a,place,middle,gap];omega
  rw [a] at u
  rw [b] at v
  simp only [splitAt,Bool.not_false,Bool.not_true,List.append_assoc,List.cons_append,
    List.nil_append] at u v ⊢
  omega

include c in
theorem align (m lo : Nat) (pos : 0<m) :
    ∃ r s k, lo≤r ∧ r+s+1≤lo+m ∧ 0<k ∧
      code (tape r s true)=code (tape r s false)+m*k := by
  obtain ⟨i,j,lt,le,h⟩ := Cascade.duplicate m (fun i => c.gain (place (lo+i))%m)
    (fun _ => Nat.mod_lt _ pos)
  let r := lo+i
  let s := j-i-1
  have e : r+s+1=lo+j := by omega
  have a := exchange c r s
  have b := c.higher (place r) (place (r+s+1)) (by unfold place;omega)
  rw [e] at a b
  have y := Nat.mod_add_div (c.gain (place r)) m
  have z := Nat.mod_add_div (c.gain (place (lo+j))) m
  change c.gain (place r)%m=c.gain (place (lo+j))%m at h
  refine ⟨r,s,c.gain (place (lo+j))/m-c.gain (place r)/m,by omega,by omega,?_,?_⟩
  · have := Nat.lt_of_mul_lt_mul_left
      (show m*(c.gain (place r)/m)<m*(c.gain (place (lo+j))/m) by omega)
    omega
  rw [Nat.mul_sub]
  omega

end Rule30.QueueVeto
