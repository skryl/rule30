import Rule30.TrackSpoolQuotientDelayPaceTripleSign
import Rule30.TrackSpoolQuotientDelayPaceChargeFeedback

/-!
An exact three-command queue projection from one third-departure
time. The old second and third symbols at weights 1088 and 2176
are skipped. All suffix digits and the three new optional appendants
are retained. The first suffix digit is present as a raw cell.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Triple
open Order (Word binary bits)
open Charge.Queue (baseTime)
open HiddenTile.Relay (put)
open LampStop.Octave.Half (parity)
open Ruler (frame)
set_option maxHeartbeats 5000000

def amount (n t : Nat) := t-332-68*baseTime (n+2)
def firstFlag (n t : Nat) := parity (amount n t/68)
def secondFlag (n t : Nat) := decide (amount n t%2=0)
def thirdFlag (n t : Nat) := parity (amount n t/2)
def tape (n t : Nat) := bits n (amount n t/4352)
def output (n t : Nat) : CTS.Config Dense.program :=
  ⟨Dense.second,tape n t++(if firstFlag n t then [true] else [])++
    (if secondFlag n t then [false] else [])++(if thirdFlag n t then [true] else [])⟩

theorem value (b d e g : Bool) (w : Word) :
    amount w.length (time b d e g w)=4352*binary w+2176*e.toNat+
      1088*d.toNat+68*b.toNat+pause d+span g := by
  rw [amount,time,start,shot,atTime,wait,arm,binary,binary,List.length_cons,List.length_cons,
    show w.length+1+1=w.length+2 by omega]
  omega

theorem read (b d e g : Bool) (w : Word) :
    let t := time b d e g w
    firstFlag w.length t=b ∧ secondFlag w.length t=d ∧
      thirdFlag w.length t=g ∧ tape w.length t=w := by
  let n := amount w.length (time b d e g w)
  have h : n=4352*binary w+2176*e.toNat+1088*d.toNat+68*b.toNat+
      pause d+2*g.toNat := value b d e g w
  have a : pause d≤1 := by cases d <;> decide
  have c (f : Bool) : f.toNat≤1 := by cases f <;> decide
  have x := c b
  have y := c d
  have z := c e
  have v := c g
  have t (f : Bool) : decide (f.toNat=1)=f := by cases f <;> decide
  have l : decide (pause d=0)=d := by cases d <;> decide
  change parity (n/68)=b ∧ decide (n%2=0)=d ∧ parity (n/2)=g ∧ bits w.length (n/4352)=w
  rw [parity,parity,show n/4352=binary w by omega,show n/68%2=b.toNat by omega,
    show n%2=pause d by omega,show n/2%2=g.toNat by omega,t,t,l]
  exact ⟨rfl,rfl,rfl,by simpa using Order.low w []⟩

theorem result (b d e g : Bool) (w : Word) :
    output w.length (time b d e g w)=
      ⟨Dense.second,w++(if b then [true] else [])++(if d then [false] else [])++
        (if g then [true] else [])⟩ := by
  obtain ⟨a,c,f,h⟩ := read b d e g w
  rw [output,a,c,f,h]

theorem source {x : Row} {j : Int} {b d e : Bool} {w : Word} {r s t : Nat}
    (h : Follow (load x j b (d::e::w)) j r s t) :
    let y := load x j b (d::e::w)
    let a := Tag.state Dense.program Dense.start (Dense.pairs (b::d::e::w))
    output w.length t=CTS.next (CTS.next (CTS.next a)) ∧
    frame y r (core j+1)=(!b) ∧ frame y r (port j+4)=(!d) ∧
    frame y (s+1) (port j+1)=e ∧ frame y (s+2) (port j+1)=(!e) ∧
    frame y t (port j)=parity (binary w) := by
  obtain ⟨a,c,f⟩ := h.unique (follow x j b d e w)
  obtain ⟨_,p,_,q,l,_,u⟩ := live x j b d e w
  dsimp only
  rw [a,c,f,Nat.add_assoc _ (pause d) 2]
  refine ⟨?_,(detect x j b d e w).2.2,p,q,l,u⟩
  rw [result,Dense.sweep]
  cases b <;> cases d <;> cases e <;>
    simp [CTS.initial,CTS.next,Dense.program,Dense.start,Dense.second]

theorem feedback (x : Row) (j : Int) (b d e : Bool) (w : Word) (g : Bool) :
    let y := load x j b (d::e::w)
    let t := start b (d::e::w)+arm d
    let k := port j+1
    let z := put (frame y t) k (!g)
    frame y t k=(!e) ∧ z k=(!g) ∧ (∀i,i≠k → z i=frame y t i) ∧
    Three z (port j) g (parity (binary w)) ∧
    t+(span g+4)=time b d e g w ∧
    output w.length (t+(span g+4))=
      ⟨Dense.second,w++(if b then [true] else [])++(if d then [false] else [])++
        (if g then [true] else [])⟩ := by
  have a := lastEdit (contact x j b d e w).2.2 g
  rw [←Ruler.add] at a
  exact ⟨(live x j b d e w).2.2.2.2.1,by rw [put,if_pos rfl],
    fun i l => by rw [put,if_neg l],a,rfl,result b d e g w⟩

theorem next (x : Row) (j : Int) (b d e f : Bool) (w : Word) :
    let v := f::w
    let y := load x j b (d::e::v)
    let t := time b d e e v
    let z := output v.length t
    let a := run y t (port j+↑t)
    a=f ∧ z.tape=a::z.tape.drop 1 ∧
    (CTS.next z).tape=z.tape.drop 1++(if a then [false] else []) := by
  have a := (live x j b d e (f::w)).2.2.2.2.2.2
  rw [Charge.Queue.tailBit] at a
  change frame (load x j b (d::e::f::w)) (time b d e e (f::w)) (port j)=f at a
  rw [frame] at a
  dsimp only
  rw [a,result]
  cases f <;> simp [CTS.next,Dense.program,Dense.second]

end Rule30.TrackSpool.Quotient.Delay.Pace.Triple
