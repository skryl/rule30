import Rule30.TrackSpoolSpindlePortalShadePair

/-!
The two updated bits form one residue modulo four. Starting immediately
after the 60-tick initialization, every full U adds one on these same
rays. After complete pairs the terminal remainder contributes two
plus the low input bit, including a carry into the high ray.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
variable {x s : Tape} {n i : Nat} {a b c : Bool}

def value (b c : Bool) := b.toNat+2*c.toNat

theorem tick (p : Future x n clock) :
    value (steps x 15 n) (steps x 15 (n+1))=(value (x n) (x (n+1))+1)%4 := by
  have e : steps x 15 n=next clock (x n) := bit p
  have d : steps x 15 (n+1)=next (issueBit clock (x n)) (x (n+1)) := by
    have h := bit (pushOne p)
    rwa [show (issueBit clock (x n)).length=15 by cases x n <;> rfl] at h
  rw [e,d]
  cases x n <;> cases x (n+1) <;> decide +kernel

theorem number (i : Nat) (b c : Bool) :
    value (b ^^ odd i) (result i b c)=(value b c+i+2)%4 := by
  have h : i=4*(i/4)+2*(odd (i/2)).toNat+(odd i).toNat := by
    by_cases l : i%2=1 <;> by_cases t : i/2%2=1 <;> simp [odd,l,t] <;> omega
  have r : ∀a d b c : Bool,
      value (b ^^ a) (!(c ^^ d ^^ (a && b)))=(value b c+(2*d.toNat+a.toNat)+2)%4 :=
    by decide +kernel
  rw [result,digit,r]
  omega

theorem sum (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=load false (data b c s)) :
    let y := steps x (base i+3)
    value (y (n+89)) (y (n+90))=(value b c+i+2)%4 := by
  obtain ⟨_,_,_,_,_,r,t⟩ := view l h d
  dsimp only
  rw [r,t,number]

theorem written {k : Nat} (l : 0<k) (a b c : Bool) :
    let y := read k a b c
    value (y 3 89) (y 3 90)=(value b c+2*k+a.toNat+2)%4 := by
  obtain ⟨u,r,p,q⟩ := timing l a
  obtain ⟨_,_,_,_,g,w⟩ := observed u b c
  dsimp only [read,probe] at *
  rw [p,q] at g w
  rw [g,w,number,r,←Nat.add_assoc]

end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
