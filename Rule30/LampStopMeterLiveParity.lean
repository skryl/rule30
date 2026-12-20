import Rule30.LampStopMeterLiveXor

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxHeartbeats 18000000

/-!
At every accepted slot a local pin takes the conjunction of a
new independent operand and the running parity. Each preceding
charge pushes this read twelve ticks later, entirely on the same orbit.
-/
namespace Field.Machine.Finite.Beacon.Parity

open Dispatch (compose follow arrival incomingCharge leaving Selected)
variable {p q : Bits} {m k d : Nat}

def count (a b : Bits) (m : Nat) := 35+39*m+total a b 0 (m+1)
def result (a : Bits) (m : Nat) := bit a 0 (m+1)
def prior (a b : Bits) (k d : Nat) := 26+39*d+total a b (k+1) d
def age (a b : Bits) (k d : Nat) := 355+468*d+12*total a b (k+1) d
def site (a b : Bits) (k d : Nat) : Int := ↑(port k)+↑(age a b k d)-53

private theorem act (a b : Bits) (k : Nat) (c : Bool) :
    ((script a b) k).act c=⟨c ^^ a k,31+((c ^^ a k) && b k).toNat⟩ := by
  change (⟨c ^^ a k,22+(Charge.toll (b k) (c ^^ a k)+0)⟩ : Registers)=_
  congr 1
  unfold Charge.toll
  omega

private theorem back (a b : Bits) (k d : Nat) :
    Dispatch.incoming (script a b) k d=
      ⟨bit a (k+1) (d+1),35+39*d+total a b (k+1) (d+1)⟩ := by
  induction d generalizing k with
  | zero =>
    rw [Dispatch.incoming,act,total,total,bit,bit]
    simp only [compose]
    congr 1
    omega
  | succ d ih =>
    rw [Dispatch.incoming,ih,act, total.eq_2 a b (k+1) (d+1), bit.eq_2 a (k+1) (d+1)]
    simp only [compose]
    congr 1
    omega

theorem ready (a b : Bits) (k d : Nat) :
    incomingCharge (toggle a) b (fun _ => Dispatch.idle) (k+d) k=
      ⟨bit a k (d+1),prior a b k d⟩ := by
  rw [incomingCharge,arrival]
  change (let g := if k+d=k then (⟨true,4⟩ : Registers)
                   else let z := Dispatch.incoming (script a b) k (k+d-(k+1))
                        ⟨z.data,z.pulses+8⟩
          compose g ((toggle a k).act g.data))=_
  cases d with
  | zero => rw [if_pos (show k+0=k by rfl)]; rfl
  | succ d =>
    rw [if_neg (by omega),show k+(d+1)-(k+1)=d by omega,back,bit.eq_2 a k (d+1)]
    change (⟨bit a (k+1) (d+1) ^^ a k,
      35+39*d+total a b (k+1) (d+1)+8+22⟩ : Registers)=_
    congr 1
    unfold prior
    omega

theorem readout (a b : Bits) (h : Selected p q (k+d)) :
    let c := bit a k (d+1)
    let z := follow (script a b) k c
    Charge.Outcome (load p q a b) (port k) (prior a b k d) c (b k) z.pulses z.data := by
  have g := Dispatch.charge (k:=k) (toggle a) b (fun _ => Dispatch.idle) h (by omega)
  rw [ready,show Dispatch.chargeEdge 382 0 k=port k by unfold Dispatch.chargeEdge Dispatch.edge port;omega] at g
  simp only [leaving,compose,Dispatch.idle,Nat.zero_add] at g
  exact g

theorem active (a b : Bits) (h : Selected p q (k+d)) :
    run (load p q a b) (age a b k d) (site a b k d)=(bit a k (d+1) && b k) := by
  have g := (readout a b h).generated
  rw [Charge.read,Charge.pin,Dispatch.site,
    show Charge.moment (prior a b k d)=age a b k d by unfold prior age Charge.moment Charge.base;omega] at g
  exact g

theorem first (a b : Bits) (h : Selected p q m) :
    First (load p q a b) (due 5 (count a b m) (result a m)-7) (result a m) := by
  have g := (readout (k:=0) (d:=m) a b (p:=p) (q:=q) (by rw [Nat.zero_add];exact h)).result
  rw [follow] at g
  rw [count,total,show 35+39*m+(total a b (0+1) m+(bit a 0 (m+1) && b 0).toNat)=
      prior a b 0 m+Charge.toll (b 0) (bit a 0 (m+1))+0 by unfold prior Charge.toll;omega]
  exact g

theorem silence (a b : Bits) (h : ∀k,(p k && q k)=false) (t : Nat) (c : Bool) :
    ¬Signal (load p q a b) t c := Dispatch.silent (script a b) h _ _

end Field.Machine.Finite.Beacon.Parity
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
