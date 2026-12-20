import Rule30.TrackSpoolQuotientDelayPaceChargeRollEvent

/-!
Read the two requested appendants and the remaining arbitrary tape
from the second first-departure time. The old second digit at weight
1088 is no longer part of the decoded queue. The low timing position
holds the newly selected zero appendant.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Roll
open Order (Word binary bits)
open Queue (baseTime outTime)
open HiddenTile.Relay (put)
open LampStop.Octave.Half (parity)
open Ruler (frame)
set_option maxHeartbeats 4000000

def amount (n r : Nat) := r-549-68*baseTime (n+1)
def flag (n r : Nat) := parity (amount n r/68)
def zeroFlag (n r : Nat) := decide (amount n r%2=0)
def tape (n r : Nat) := bits n (amount n r/2176)
def output (n r : Nat) : CTS.Config Dense.program :=
  ⟨Dense.start,tape n r++(if flag n r then [true] else [])++
    (if zeroFlag n r then [false] else [])⟩

theorem value (b d g : Bool) (w : Word) :
    amount w.length (endTime b d g w)=
      2176*binary w+1088*d.toNat+68*b.toNat+pause g := by
  rw [amount,endTime,outTime,date,written,List.length_cons,Order.binary]
  omega

theorem read (b d g : Bool) (w : Word) :
    let r := endTime b d g w
    flag w.length r=b ∧ zeroFlag w.length r=g ∧ tape w.length r=w := by
  dsimp only
  rw [flag,zeroFlag,tape,parity,value]
  have a : pause g≤1 := by cases g <;> decide
  have f : d.toNat≤1 := by cases d <;> decide
  have c : b.toNat≤1 := by cases b <;> decide
  rw [show (2176*binary w+1088*d.toNat+68*b.toNat+pause g)/2176=binary w by omega,
    show (2176*binary w+1088*d.toNat+68*b.toNat+pause g)/68%2=b.toNat by omega,
    show (2176*binary w+1088*d.toNat+68*b.toNat+pause g)%2=pause g by omega]
  exact ⟨by cases b <;> decide,by cases g <;> decide,by simpa using Order.low w []⟩

theorem result (b d g : Bool) (w : Word) :
    output w.length (endTime b d g w)=
      ⟨Dense.start,w++(if b then [true] else [])++(if g then [false] else [])⟩ := by
  obtain ⟨a,c,f⟩ := read b d g w
  rw [output,a,c,f]

theorem source {x : Row} {j : Int} {b d : Bool} {w : Word} {r : Nat}
    (h : First (frame (load x j b (d::w))) j w.length r) :
    output w.length r=
      CTS.next (CTS.next (Tag.state Dense.program Dense.start (Dense.pairs (b::d::w)))) := by
  rw [h.unique (first x j b d w),result,Dense.sweep]
  cases b <;> cases d <;> simp [CTS.initial,CTS.next,Dense.program,Dense.start]

theorem live (x : Row) (j : Int) (b d : Bool) (w : Word) :
    let y := load x j b (d::w)
    let t := outTime b (d::w)
    let r := endTime b d d w
    let k := port j
    run y t (k-1+↑t)=(!d) ∧ run y r (k+1+↑r)=d ∧
    run y (r+1) (k-3+↑(r+1:Nat))=parity (binary w) ∧
    run y (r+2) (k-3+↑(r+2:Nat))=(!parity (binary w)) := by
  have h := normal (contact x j b d w)
  obtain ⟨a,_,_,_,c,f,g⟩ := h
  simp only [←Ruler.add,←Nat.add_assoc] at c f g
  rw [frame] at a c f g
  exact ⟨a,c,f,g⟩

theorem feedback (x : Row) (j : Int) (b d : Bool) (w : Word) (g : Bool) :
    let y := load x j b (d::w)
    let t := outTime b (d::w)
    let k := port j-1
    let z := put (frame y t) k (!g)
    let r := endTime b d g w
    frame y t k=(!d) ∧ z k=(!g) ∧
    (∀i,i≠k → z i=frame y t i) ∧
    First (resume y z t) j w.length r ∧
    output w.length r=⟨Dense.start,w++(if b then [true] else [])++(if g then [false] else [])⟩ ∧
    frame z (pause g+1) (port j-3)=parity (binary w) ∧
    frame z (pause g+2) (port j-3)=(!parity (binary w)) := by
  obtain ⟨a,h⟩ := trial x j b d w g
  exact ⟨(normal (contact x j b d w)).1,h.1,fun i l => by rw [put,if_neg l],a,
    result b d g w,h.2.2.2.2.2⟩

theorem next (x : Row) (j : Int) (b d e : Bool) (w : Word) :
    let y := load x j b (d::e::w)
    let r := endTime b d d (e::w)
    let z := output (w.length+1) r
    let k := port j-3
    let head := run y (r+1) (k+↑(r+1:Nat))
    let action := run y (r+2) (k+↑(r+2:Nat))
    head=e ∧ action=(!e) ∧ z.tape=head::z.tape.drop 1 ∧
    (CTS.next z).tape=z.tape.drop 1++(if action then [] else [true]) := by
  obtain ⟨_,_,f,g⟩ := live x j b d (e::w)
  dsimp only
  rw [f,g,Queue.tailBit,←show (e::w).length=w.length+1 by rfl,result]
  cases e <;> simp [CTS.next,Dense.program,Dense.start]

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Roll
