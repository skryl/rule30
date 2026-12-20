import Rule30.LampStopMeterLiveCausal
import Rule30.GridRevisitVisitDispatchReuse

/-!
Recurrent-dispatch high output on the even low phase, including
the surrounding digits needed to begin a physical return to the west.
The later proof adds material only strictly west of ray 35.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace Dispatch.Return

def date (j : Nat) := time j+23
def phase := (history.reverse.take 11).reverse
def code (d : Bool) : Nat := 0x25b8b8f06+2^35*d.toNat
def origin (d : Bool) := epoch false false d+1
def response (d : Bool) :=
  Repeat.manyBits phase
    (Repeat.manyBits (stack (origin d%64)) (page (index (origin d/64))))

theorem check (d : Bool) : response d%2^36=code d := by cases d <;> decide +kernel

variable {j k a : Nat} {d : Bool}

theorem snapshot (a j : Nat) :
    strip a (date j)=fillTrace phase (side 3 true (a+17+j+1)) := by
  let i := date j
  have f := Visit.pair i a 3 true (by unfold i date time;omega : j+1≤i)
  have q := f.1.lead
  rw [show i-(j+1)=i-(j+3)+2 by unfold i date time;omega] at q
  change Future _ _ history.reverse at q
  have v := Live.split (u:=phase) (a:=history.reverse.drop 11)
    (x:=steps (input i a 3 true) (time (j+1))) (n:=port i)
    (by rw [phase,List.reverse_reverse,List.take_append_drop];exact q)
  have b := v.1
  rw [At,show phase.length=11 by rfl] at b
  rw [limit a i _ (by unfold i;omega),show date j=time (j+1)+11 by unfold date time;omega,
    steps_add,Repeat.before,b,f.2,←Nat.add_assoc]

theorem bits (h : a+17+j=sum false (2*k)) (r : Nat) (l : r<36) :
    strip a (date j) r=(code (odd k)).testBit r := by
  have eq : (a+17+j+1)%32768=origin (odd k) := by
    unfold origin epoch which odd
    unfold sum which at h
    simp only [Bool.false_eq_true,if_false] at h
    by_cases z : k%2=1
    · simp [z];omega
    have q : k%2=0 := by omega
    simp [q];omega
  let v := a+17+j+1
  have w := grid (v/64)
  rw [show index (v/64)=index (origin (odd k)/64) by
    apply Fin.ext;unfold index v;simp only;omega] at w
  have u := fillLocalMany w (stack (origin (odd k)%64))
  rw [add,show 64*(v/64)+origin (odd k)%64=a+17+j+1 by unfold v;omega] at u
  rw [snapshot,fillLocalMany u phase _ l,Repeat.many_ok,Repeat.many_ok,
    ←check, Nat.testBit_mod_two_pow,decide_eq_true l]
  rfl

theorem high (h : a+17+j=sum false (2*k)) :
    strip a (date j) 35=odd k := by
  rw [bits h _ (by decide)]
  cases odd k <;> decide

end Dispatch.Return
end Rule30.Grid.Revisit.Visit
