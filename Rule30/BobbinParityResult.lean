import Rule30.BobbinParityPeriod

/-! Unbounded raw control on one growing five-rule orbit, and an alarm-causal rank-15 gate during a genuine wait. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Parity
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open RawCounter (parity mixed)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {a b : Bool} {u v w : Word} {i j k m n p q r s t : Nat}

theorem rank15 (n : Nat) :
    mixed 15 (table n 0)=true ∧
      ((List.range 256).filter (fun q => mixed 15 (table n q))).length=151 ∧
      (∀ m,m<32768 →
        let t := time 0 m
        Contact.write≤t ∧ t+1≤Contact.read ∧
        sensed n t=table n 0 (label n 0 m) ∧
        raw n (t+1)=(raw n t ^^ sensed n t) ∧ effective n t ∧ effective n (t+1)) := by
  refine ⟨(phases n 0 (by decide)).trans (by decide +kernel),?_,
    fun _ e => natural _ _ _ (by decide) e⟩
  have h : (List.range 256).filter (fun q => mixed 15 (table n q))=
      (List.range 256).filter signature.testBit := by
    apply List.filter_congr
    intro q g
    exact phases _ _ (List.mem_range.mp g)
  rw [h]
  decide +kernel

theorem allDirections (n : Nat) (mask : Nat → Bool) (h : ∃ i<15,mask i=true) :
    ∃ m j,m<32768 ∧ j<32768 ∧ Shift mask 15 (label n 0 m) (label n 0 j) ∧
      sensed n (time 0 m)=false ∧ sensed n (time 0 j)=true ∧
      effective n (time 0 m+1) ∧ effective n (time 0 j+1) :=
  directionAt _ _ (by decide) (rank15 n).1 mask h

theorem physical (n q k m : Nat) :
    let t := q+256*m
    let x := Contact.real n true true t
    let j := Crossing.point (Contact.delay n) t ((board n).tap k)
    digit (board n) q m k=x j ∧
    control (board n) q m k=(x (j+1) || x (j+2)) ∧
    Contact.real n true true (t+1) (j+1)=(x j ^^ (x (j+1) || x (j+2))) := by
  dsimp only
  have p : state (board n) q m=
      Contact.view n (Contact.real n true true (q+256*m)) (q+256*m) :=
    (Contact.physical _ _ _ _).symm
  rw [digit,control,p,Contact.view,Crossing.view]
  refine ⟨rfl,?_,?_⟩
  · have d (z : Int) : Crossing.point (Contact.delay n) (q+256*m) ((board n).tap k+z)=
        Crossing.point (Contact.delay n) (q+256*m) ((board n).tap k)+z := by
      unfold Crossing.point;omega
    simp only [Crossing.view,d]
  rw [Contact.real,run,Rule30.step,Int.add_sub_cancel,Int.add_assoc]
  rfl

theorem unbounded (n : Nat) :
    (∀ t,¬Crossing.alarm.fires (Contact.real n true true t)) ∧
    Pops.Growing (Pin.input true true) ∧
    (∀ q k,mixed k (update (board n) q k)=true) ∧
    (∃ q,q<256 ∧ ∀ j,∃ k,j≤k ∧ ∀ m,mixed k (gate (board n) (q+256*m) k)=true) ∧
    (∃ q,q<256 ∧ ∀ k t d,0<d →
      ∃ r i,k≤r ∧ t≤i ∧ control (board n) q (i+d) r≠control (board n) q i r) :=
  ⟨Contact.quiet n,Pin.grows,full _,common (board n),active (board n)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Parity
