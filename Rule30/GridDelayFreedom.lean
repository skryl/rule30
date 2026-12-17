import Rule30.GridDelayChain

/-!
All sixteen assignments to the updated three-bit register and the
next target occur with any chosen finite continuation. Thus the
controlled AND operates with independent data, not just on a
selection of correlated examples.
-/
namespace Rule30.Grid.DelayWord.Instruction
open Ruler (frame)
open Supply (row time)
open Reservoir (tap)
open Increment (Digit)

theorem input_bound (x u v : Word) (k : Nat) : input x u v k<8 := Nat.mod_lt _ (by decide)

theorem input_low (x u v : Word) (e : x.length=u.length) (k : Nat) :
    input x u v k%4=((Octet.operand x u v k).val+3)%4 := by
  have g := Octet.decode (Octet.ready x u v e k).1
  rw [Octet.before,(Running.result x u v e k).2.1,Octet.value] at g
  unfold input
  unfold Running.recode at g
  split at g <;> omega

def pick (s : Bool) (a : Digit) : Digit :=
  if s then ⟨(4-a.val)%4,by omega⟩ else a

theorem selected (x u v : Word) (e : x.length=u.length) (k : Nat) (a : Digit)
    (g : Octet.operand x u v k=pick (Drift.direction v) a) :
    low (middle x u v k)=a.val := by
  have d := input_low x u v e k
  rw [g] at d
  rw [(first_action x u v e k).2.1,first]
  cases h : Drift.direction v <;> simp [pick,h] at d ⊢ <;> omega

theorem all (u v : Word) (k n : Nat) (a : Digit) (b c : Bool) (f : Nat → Bool)
    (l : u.length=n+4) :
    ∃ x : Word,x.length=u.length ∧
      let y := middle x u v k
      low y=a.val ∧ high y=b ∧ extra y=c ∧
        ∀ i<n,y (tap 1 (i+2))=f i := by
  let s := Drift.direction v
  let w : Nat → Bool := fun i => if i=0 then b else if i=1 then c else f (i-2)
  obtain ⟨x,e,g,q⟩ := Supply.emit u v k (n+2) 1 (Increment.add (pick s a) s) w l 3 (by decide)
  have d := selected x u v e k a (Octet.operand_of e g)
  have p := q 0 (by omega)
  have r := q 1 (by omega)
  rw [show tap 1 0= -7 from Reservoir.positions 1 0] at p
  rw [show tap 1 1= -8 from Reservoir.positions 1 1] at r
  refine ⟨x,e,d,p,r,?_⟩
  intro i z
  have h := q (i+2) (by omega)
  simpa [w,middle] using h

theorem and_write (u v : Word) (k : Nat) (a : Digit) (b c : Bool) (l : u.length=4) :
    ∃ x : Word,x.length=u.length ∧
      let y := middle x u v k
      low y=a.val ∧ high y=b ∧ extra y=c ∧
      extra (frame (row x u v k 1) (time x u v k+5))=
        (c ^^ (b && decide (a.val≠0))) := by
  obtain ⟨x,e,d,f,g,_⟩ := all u v k 0 a b c (fun _ => false) l
  have h := (first_action x u v e k).1
  have p := (action h).2.2.1
  rw [h.1,d,g,f,middle,←Ruler.add] at p
  exact ⟨x,e,d,f,g,p⟩

theorem zero_iff (x u v : Word) (e : x.length=u.length) (k : Nat) :
    low (middle x u v k)=0 ∧ high (middle x u v k)=false ↔ input x u v k=7 := by
  obtain ⟨_,p,q,_⟩ := first_action x u v e k
  have b := input_bound x u v k
  rw [p,q,first,decide_eq_false_iff_not]
  split <;> omega

end Rule30.Grid.DelayWord.Instruction
