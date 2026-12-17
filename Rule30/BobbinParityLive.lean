import Rule30.BobbinParityAlarm

/-! Every Boolean assignment occurs at a physical gate while the high is still waiting in the queue. -/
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

def label (n q m : Nat) := word (board n) (Contact.write+q) m 15
def table (n q : Nat) := gate (board n) (Contact.write+q) 15

theorem natural (n q m : Nat) (e : q<256) (l : m<2^15) :
    let t := time q m
    Contact.write≤t ∧ t+1≤Contact.read ∧ sensed n t=table n q (label n q m) ∧
    raw n (t+1)=(raw n t ^^ sensed n t) ∧ effective n t ∧ effective n (t+1) := by
  obtain ⟨u,v⟩ := deadline q m e l
  exact ⟨u,v,((read (board n) (Contact.write+q) 15 l).1.trans (readout _ _ _)).symm,
    status _ _,directed _ _ (by omega),directed _ _ v⟩

theorem once (n q : Nat) (w : Word) (l : w.length=15) :
    ∃ m,m<2^15 ∧ label n q m=w ∧
      ∀ j,j<2^15 → label n q j=w → j=m := by
  let c := board n
  let p := Contact.write+q
  let m := seek c p w 15
  have h : m<2^15 := (search c p w 15).1
  have r := found c p w
  rw [l] at r
  exact ⟨m,h,r,fun j a f => distinct c p a h (f.trans r.symm)⟩

theorem directionAt (n q : Nat) (e : q<256) (h : mixed 15 (table n q)=true)
    (mask : Nat → Bool) (p : ∃ i<15,mask i=true) :
    ∃ m j,m<2^15 ∧ j<2^15 ∧ Shift mask 15 (label n q m) (label n q j) ∧
      sensed n (time q m)=false ∧ sensed n (time q j)=true ∧
      effective n (time q m+1) ∧ effective n (time q j+1) := by
  obtain ⟨u,v,s,f,g⟩ := direction h p
  obtain ⟨m,l,a,_⟩ := once n q _ s.1
  obtain ⟨j,k,b,_⟩ := once n q _ s.2.1
  obtain ⟨_,_,r,_,_,y⟩ := natural n q m e l
  obtain ⟨_,_,t,_,_,z⟩ := natural n q j e k
  rw [a,f] at r
  rw [b,g] at t
  exact ⟨m,j,l,k,by rw [a,b];exact s,r,t,y,z⟩

theorem pair (n q : Nat) (e : q<256) (h : mixed 15 (table n q)=true)
    (mask : Nat → Bool) (p : ∃ i<15,mask i=true) (b : Bool) :
    ∃ m j,m<2^16 ∧ j<2^16 ∧ Shift mask 15 (label n q m) (label n q j) ∧
      raw n (time q m)=b ∧ raw n (time q j)=b ∧
      raw n (time q m+1)=b ∧ raw n (time q j+1)=(!b) ∧
      Crossing.reports (Contact.trial n (time q m+1)) (Contact.arrival n) ∧
      Crossing.reports (Contact.trial n (time q j+1)) (Contact.arrival n) := by
  obtain ⟨m,j,l,k,z,⟨u,r,_⟩,v,t,_⟩ :=
    contrast (board n) (Contact.write+q) h mask p b
  rw [cell] at u v
  rw [readout] at r t
  exact ⟨m,j,l,k,z,u,v,by rw [status,u,r,Bool.xor_false],by rw [status,v,t,Bool.xor_true],
    influential _ _ (prior n _ _ e l).2,influential _ _ (prior n _ _ e k).2⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Parity
