import Rule30.QueueDialHarpLaw
import Rule30.PentaTernStream

/-! Three consecutive stages supply the three physical children of a visit. Their first-use coordinates satisfy the Tern affine law with a common intercept for every child. -/
namespace Rule30.Penta.Dial.Harp
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed
open Quint (pick)

variable {Q : Type}

def count (s : Two.Config Q) :=
  (Counter.numeral false s.x).length+(Counter.numeral false s.y).length+3
def length (s : Two.Config Q) := (Tern.start s).length
def source (j : Nat) (i : Fin 3) := 3*j+i.val
def target (s : Two.Config Q) (j : Nat) (i : Fin 3) := length s+3*j+i.val

theorem size (s : Two.Config Q) : length s=2*count s := by
  rw [length,Tern.start,List.length_map,Quint.triadLength]
  rfl

theorem identity (s : Two.Config Q) (j : Nat) (i : Fin 3) :
    destination (3*count s) (source j i)=33*target s j i := by
  rw [destination,visit,source,slot,target,size];omega

theorem coordinates (s : Two.Config Q) (j : Nat) (i : Fin 3) :
    let k := launch (source j i)
    let m := 33*target s j i
    k=33*j+11*i.val+2 ∧ m=3*k+(33*length s-6) ∧ k<m := by
  unfold target launch source slot
  rw [size]
  unfold count
  dsimp only;omega

theorem affine (s : Two.Config Q) (a b : Bool) (j : Nat) (i : Fin 3) :
    let x := board a b
    let r := source j i
    let k := launch r
    let m := 33*target s j i
    let u := late x k
    let v := late x (launch (r+1))
    u=pick a b (j+i.val) ∧ other x k=(!u) ∧ early x m=u ∧ late x m=(u && !v) ∧
    reading x r true m=(!u) ∧ nextPulse x r true m=(!u && !v) ∧
    ∀d e,answer x r d e m=(u ^^ d) ∧ answer x r d e (m+33)=(v ^^ e) ∧
      answerPulse x r d e m=((u ^^ d) && !(v ^^ e)) := by
  have h := running a b
  have l : 0<3*count s := by unfold count;omega
  let r := source j i
  have e : late (board a b) (launch r)=pick a b (j+i.val) := by
    rw [outgoing h,pick,pick,show r%2=(j+i.val)%2 by unfold r source;omega]
  have f : other (board a b) (launch r)=(!late (board a b) (launch r)) := by
    rw [outgoing h];exact (trace h r).2.2.2.2.2
  have g : destination (3*count s) r+33=destination (3*count s) (r+1) := by
    unfold destination slot visit;omega
  have z := isolated h l r
  dsimp only
  rw [←identity]
  refine ⟨e,f,copied h _ _,compared h _ _,z.1,z.2.2,?_⟩
  intro d t
  rw [g]
  exact gates h l r d t

theorem triple (s : Two.Config Q) (a b : Bool) (j : Nat) :
    let x := board a b
    let k := 33*j+2
    let m := 33*(length s+3*j)
    (early x m,early x (m+33),early x (m+66))=
      (late x k,late x (k+11),late x (k+22)) := by
  have t (i : Fin 3) :
      early (board a b) (33*(length s+3*j)+33*i.val)=
      late (board a b) (33*j+2+11*i.val) := by
    rw [show 33*(length s+3*j)+33*i.val=33*target s j i by unfold target;omega,
      show 33*j+2+11*i.val=launch (source j i) by unfold launch slot source;omega]
    exact (affine s a b j i).2.2.1
  have tripleEq {a b c d e f : Bool} (h : a=d) (g : b=e) (k : c=f) :
      (a,b,c)=(d,e,f) := by rw [h,g,k]
  exact tripleEq (t 0) (t 1) (t 2)

end Rule30.Penta.Dial.Harp
