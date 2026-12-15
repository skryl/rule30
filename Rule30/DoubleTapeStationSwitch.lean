import Rule30.DoubleTapeStationBorrow

/-! At the actual geometric zero wire, toggle one site with no
change to the receiver or any digit. The opposite branch is then
propagated through the whole carry chain, including its guard, and
the same all-time recurring detector reads that branch. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Coupled
open Ruler Two.Feedback.Five Receiver.Socket
set_option Elab.async false

def site (k d : Nat) : Int := 15+8*k+8*d
def switch (k a m n d : Nat) (p : Bool) :=
  Recurrent.toggle (run (latch k a m n d p) (Joint.test k m)) (site k d)

variable {k a m n d : Nat} {p : Bool} {y : Row}

theorem wire (small : a<4^(k+1)) (le : m≤n) (d : Nat) (p : Bool) :
    run (latch k a m n d p) (Joint.test k m) (site k d)=decide (m=n) := by
  have e := (Joint.add (live k a m n (supply d p)) small le).2.1
  rw [←add] at e
  rw [latch,station.position,shift,
    show site k d+(Transfer.floorRay k+↑(Joint.time k m)-↑(8*d:Nat)-↑(Joint.test k m))=200 by
      unfold site Transfer.floorRay Joint.time Joint.relay Joint.test;omega]
  exact e

theorem reset (k a m n d : Nat) (p : Bool) :
    switch k a m n d p=
      station (Joint.edit (core k a m n (supply d p)) k m) (Transfer.floorRay k)
        (Joint.time k m-Joint.test k m) d := by
  rw [switch,latch,station.position]
  have eq : Transfer.floorRay k+↑(Joint.time k m)-↑(8*d:Nat)-↑(Joint.test k m)=
      Transfer.floorRay k+↑(Joint.time k m-Joint.test k m:Nat)-↑(8*d:Nat) := by
    unfold Joint.time Joint.relay Joint.test
    omega
  funext i
  rw [Recurrent.toggle,shift,station,shift,Joint.edit,FromRay.change,Recurrent.toggle,eq]
  have same : i=site k d ↔
      i+(Transfer.floorRay k+↑(Joint.time k m-Joint.test k m:Nat)-↑(8*d:Nat))=200 := by
    unfold site Transfer.floorRay Joint.time Joint.relay Joint.test
    omega
  simp only [same]

theorem switched (le : m≤n) (i : Int) (hi : i≤Transfer.floorRay k+1) :
    frame (Joint.edit (core k a m n y) k m) (Joint.time k m-Joint.test k m) i=
    frame (core k a m (Joint.other m n) y) (Joint.time k m) i := by
  rw [show Joint.time k m-Joint.test k m=11+(8+8*k) by
        unfold Joint.time Joint.relay Joint.test;omega,
      show Joint.time k m=Joint.start k m+5922+(8+8*k) by
        unfold Joint.time Joint.relay;omega,
      add (Joint.edit _ _ _),add (core _ _ _ _ _) _ (8+8*k),add (core _ _ _ _ _) _ 5922]
  apply light_cone
  intro j _ top
  exact Joint.branch (live k a m n y) (live k a m (Joint.other m n) y) le
    (common _ _ _ _ _ _) j (by unfold Transfer.floorRay at hi;omega)

theorem switch.terminal (small : a<4^(k+1)) (le : m≤n) (wide : d=83 ∨ 608≤d) :
    Terminal (switch k a m n d p) (Joint.time k m-Joint.test k m) d p
      (Joint.flag a m (Joint.other m n)) := by
  rw [reset]
  have f := live k a m (Joint.other m n) (supply d p)
  have g := Joint.larger m n
  apply Terminal.ofPoint _ _ _ wide
  · intro i hi
    rw [point,shift,switched le _ (by omega)]
    exact supplied g i hi
  · rw [switched le _ (by omega),guard f g]
  rw [switched le _ (by omega),Joint.result f small g]

theorem switch.pulse (small : a<4^(k+1)) (le : m≤n)
    (wide : Port.depth (Joint.time k m)≤d) (v : Nat) :
    alarm.fires (run (switch k a m n d false) v) ↔
    m<n ∧ a=0 ∧ ∃ i, Joint.test k m+v=date k m d+606*i := by
  have h := switch.terminal (p:=false) small le
    (Or.inr (by unfold Port.depth at wide;omega : 608≤d))
  have e : Joint.test k m≤Joint.time k m := by
    unfold Joint.test Joint.time Joint.relay;omega
  rw [h.clock (by unfold Port.depth at *;omega)]
  rw [Joint.flag,Joint.reverse]
  have eq : (false≠(!decide (m=n) && decide (a=0))) ↔ m<n ∧ a=0 := by
    by_cases g : m=n <;> simp [g] <;> omega
  rw [eq,and_assoc]
  exact and_congr Iff.rfl (and_congr Iff.rfl (exists_congr (fun _ => by unfold date;omega)))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Coupled
