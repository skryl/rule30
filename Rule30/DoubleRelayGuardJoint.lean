import Rule30.DoubleRelayGuardInfinite
import Rule30.DoubleRelayGuardStation

/-!
Two independent unbounded operands, one working packet and a fixed
stationary detector. A separate repeated circuit recycles the
physical decision forever. Its arithmetic banks are fresh each pass.
-/
namespace Rule30.Two.Feedback.Five.OutPort
open Packet Recurrent

def counter (a k : Nat) (h : a<2^k) : Batch := ⟨positive,a,k,h⟩
def accept := Device.key 4

private theorem accepted (q : Bool) : accept.action (Receiver.result q)=0 ↔ q=true := by
  cases q <;> decide +kernel

variable {a b k l n : Nat} {x : Row} {w : Widths}

theorem paired (f : a<2^k) (g : b<2^l) (s : State) (d : Nat) :
    let left := counter a k f
    let right := counter b l g
    let z := initial [left,right] accept d s
    let x := gate z
    let y := gate (left.after z)
    x 0=positive s ∧ opening x k=a ∧
    closing x k+(x 0).toNat=a+2^k*(front x k 0).toNat ∧
    front x k 0=(positive s && decide (a=0)) ∧
    y 0=front x k 0 ∧ opening y l=b ∧
    closing y l+(y 0).toNat=b+2^l*(front y l 0).toNat ∧
    front y l 0=(y 0 && decide (b=0)) := by
  have r := (live [counter a k f,counter b l g] accept d s).1
  rw [Trace,Trace] at r
  obtain ⟨⟨c,_,u,h,o,_⟩,⟨e,_,p,m,j,_⟩,_⟩ := r
  have z (q : Bool) : positive (Receiver.result q)=q := by cases q <;> rfl
  refine ⟨c,u,h,o,?_,p,m,?_⟩
  · exact e.trans ((z (positive s && decide (a=0))).trans o.symm)
  rw [e];exact j

theorem joint (f : a<2^k) (g : b<2^l) (s : State) (t : Nat) :
    let ds := [counter a k f,counter b l g]
    detector.fires (run (board ds accept s) t) ↔
      t=date ds accept ∧ s=4 ∧ a=0 ∧ b=0 := by
  dsimp only
  rw [pulse,exec,exec,exec,Batch.act,Batch.act,accepted]
  have z (q : Bool) : positive (Receiver.result q)=q := by cases q <;> rfl
  simp [counter,z,positive,Receiver.result,and_assoc]

def bankValue (k : Nat) (x : Row) := closing (step x) k

theorem Round.amount (r : Round k x) :
    bankValue k x=(if x 0 then 0 else 2^k-1) := by
  have h := r.2.2.2.2.2.1
  rw [r.2.2.2.1,r.2.2.1] at h
  unfold bankValue
  cases b : x 0 <;> simp [b] at h ⊢ <;> omega

theorem Round.packet (r : Round k x) :
    let z := front (step x) k
    Has (frame z 5) 0 8 (Five.packet (Receiver.result (!x 0))) ∧
    Has (frame z 15) 0 8 (Five.packet (encode (!x 0))) := by
  have h := r.2.2.2.2.2.2.2.2
  rw [r.2.2.2.1,r.2.2.1] at h
  exact h

theorem opposite (w : Widths) (q : Bool) (n i : Nat) :
    let m := n+1+i
    let x := stage w q m
    let y := replay w q n i
    bankValue (w m) x+bankValue (w m) y=2^(w m)-1 ∧
    Has (frame (front (step x) (w m)) 5) 0 8 (packet (Receiver.result (!x 0))) ∧
    Has (frame (front (step y) (w m)) 5) 0 8 (packet (Receiver.result (x 0))) := by
  obtain ⟨_,e,r⟩ := persistent w q n i
  have s := (sustained w q (n+1+i)).2.2
  have t := r.packet.1
  rw [e,Bool.not_not] at t
  refine ⟨?_,s.packet.1,t⟩
  rw [s.amount,r.amount,e]
  cases stage w q (n+1+i) 0 <;> simp

/-- This last family uses a specified, increasing input profile.
    The eventually periodic theorem above is for constant widths. -/
theorem growing (n : Nat) :
    bankValue (2*n) (stage id false (2*n))=2^(2*n)-1 ∧
    bankValue (2*n+1) (stage id false (2*n+1))=0 := by
  obtain ⟨e,_,a⟩ := sustained id false (2*n)
  obtain ⟨f,_,b⟩ := sustained id false (2*n+1)
  simp only [id] at a b
  rw [a.amount,b.amount,e,f,phases]
  simp [phase,show 2*n%2=0 by omega]

end Rule30.Two.Feedback.Five.OutPort
