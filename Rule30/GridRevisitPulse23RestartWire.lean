import Rule30.GridRevisitPulse23RestartPort

/-!
A literal wire to the pulse restarter. The common ten-ray preamble turns any first-trit test into one raw bit. Its two values enter precisely the same bank and select counts zero and one. Forcing the actual wire changes no other initial or later input.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Restart

def plate : Nat := 486
def pack (s : Tape) := Rec.concat plate.testBit 10 (fillTrace [hot] (body s))

structure Contact (x : Tape) (n : Nat) (b : Bool) (s : Tape) : Prop where
  ready : state x (n+8)=hot
  pin : x (n+8)=b
  pad : x (n+9)=true
  stock : drop x (n+10)=body s

def setPin (x : Tape) (i : Nat) (b : Bool) : Tape := fun j => if j=i then b else x j

variable {x s : Tape} {n k : Nat} {b : Bool}

private theorem gate (p q : Carry) (l : p=cold → q≠warm) :
    (walk [p,q] plate.testBit 8).drop 1=[hot] ∧
    ((walk [p] plate.testBit 9).headD cold).bit = (p != cold) ∧
    walk [p] plate.testBit 10=[hot] := by
  cases p <;> cases q <;> revert l <;> decide +kernel

theorem connect (z : drop x n=pack s) :
    Contact (scan x) n (state x n != cold) s := by
  have w : Window x n 10 plate.testBit := fun i l => (congrFun z i).trans (if_pos l)
  obtain ⟨a,b,c⟩ := gate (state x n) (state (scan x) n) fun p q => no01 x n ⟨p,q⟩
  have e : trace x (n+8) 2=walk [state x n,state (scan x) n] plate.testBit 8 :=
    (Profile.step x n 2 8).trans (cover (fun i l => w i (by omega)) _)
  have f : trace x (n+9) 1=walk [state x n] plate.testBit 9 :=
    (Profile.step x n 1 9).trans (cover (fun i l => w i (by omega)) _)
  have g : At x (n+10) [hot] :=
    ((Profile.step x n 1 10).trans (cover w _)).trans c
  rw [←e] at a
  rw [←f] at b
  refine ⟨(List.cons.inj a).1,b,?_,?_⟩
  · exact congrArg Carry.bit (List.cons.inj g).1
  · exact Profile.restore _ g (by rw [Rec.split,z,pack,Rec.tail])

theorem Contact.change (h : Contact x n b s) (v : Bool) :
    Contact (setPin x (n+8) v) n v s := by
  have u (i : Nat) (l : i≤n+8) :
      state (setPin x (n+8) v) i=state x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [state,state,ih (by omega),setPin,if_neg (by omega)]
  refine ⟨(u _ (by omega)).trans h.ready,if_pos rfl,?_,?_⟩
  · exact (if_neg (by omega : n+9≠n+8)).trans h.pad
  · funext i
    exact (if_neg (by omega : n+10+i≠n+8)).trans (congrFun h.stock i)

theorem Contact.fire (h : Contact x n b s) :
    Counts (passes x 26) (n+177) b.toNat ∧ drop (passes x 26) (n+177)=s := by
  have v : signal (state x (n+10))=b := by
    rw [show n+10=n+8+1+1 by omega,state,state,h.ready,h.pin,h.pad]
    cases b <;> rfl
  have f := restart h.stock
  rw [v] at f
  exact f

theorem Contact.force (h : Contact x n b s) (v : Bool) :
    Counts (passes (setPin x (n+8) v) 26) (n+177) v.toNat ∧
    drop (passes (setPin x (n+8) v) 26) (n+177)=s := (h.change v).fire

theorem write (h : Counts x n k) (z : drop x n=pack s) :
    Contact (scan x) n (k==0) s := by
  have a : (state x n != cold)=(k==0) := by
    have f := decision h false
    rw [show (test false).apply (state x n)=(state x n != cold) by
      cases state x n <;> rfl] at f
    simpa using f
  rw [←a]
  exact connect z

theorem fresh (h : Counts x n k) (z : drop x n=pack s) :
    Counts (passes x 27) (n+177) (k==0).toNat ∧ drop (passes x 27) (n+177)=s := by
  rw [show 27=1+26 by decide,passes_add]
  exact (write h z).fire

end Restart

end Rule30.Grid.Revisit.Pulse23
