import Rule30.TrackSpoolSpindlePortalContactSeparate

/-!
A family of ordinary finite programs. Charge the incoming marker,
test the resulting counter, then add one and continue charging
unconditionally. The resulting duration is n or n+1.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)

def program (n : Nat) : List Op :=
  .add false :: .test false :: .basic (true,true) :: List.replicate (n-1) (.add false)
def countTo (i m : Nat) := 2^i*(m+1)
def commands (i m : Nat) := program (countTo i m)
def input (i m : Nat) (a b : Bool) := board (commands i m) i a b
def endAt (i m : Nat) := 1774+510*countTo i m
def instant (i m : Nat) (a b : Bool) := Ruler.frame (input i m a b) (endAt i m)

theorem charges (k n : Nat) :
    let v := List.replicate k (Op.add false)
    Restart.Valid v (n,true) ∧ (Restart.finish v (n,true)).1=n+k ∧
    Restart.span v=713*k ∧ Restart.age v=495*k := by
  induction k generalizing n with
  | zero => simp [Restart.Valid,Restart.finish,Restart.span,Restart.age]
  | succ k ih =>
    dsimp only
    obtain ⟨w,q,c,p⟩ := ih (n+1)
    rw [List.replicate_succ,Restart.Valid,Restart.finish,
      show (Op.add false).eval (n,true)=(n+1,true) by rfl,q]
    exact ⟨⟨trivial,w⟩,by omega,by
      change 713+Restart.span _=_
      rw [c];omega,by
      change 495+Restart.age _=_
      rw [p];omega⟩

theorem length {n : Nat} (l : 0<n) :
    Board.cut (program n)=2562+713*n ∧ Restart.delay (program n)=1774+495*n := by
  obtain ⟨_,_,u,t⟩ := charges (n-1) 0
  change 22+(713+(724+(1816+Restart.span _)))=_ ∧ 4+(495+(495+(1275+Restart.age _)))=_
  rw [u,t];omega

theorem timed {n : Nat} (l : 0<n) (a : Bool) :
    Restart.Valid (program n) (0,a) ∧ Board.count (program n) a=n+a.toNat := by
  obtain ⟨u,t,_⟩ := charges (n-1) (a.toNat+1)
  rw [Board.count,program,Restart.Valid,Restart.Valid,Restart.Valid,Restart.finish,
    Restart.finish,Restart.finish]
  rw [show (Op.basic (true,true)).eval ((Op.test false).eval ((Op.add false).eval (0,a)))=
    (a.toNat+1,true) by cases a <;> rfl,t]
  exact ⟨⟨trivial,trivial,by cases a <;> simp [Restart.Op.ok,Grid.Revisit.ClockRail.Machine.legal],u⟩,by omega⟩

theorem positive (i m : Nat) : 0<countTo i m := Nat.mul_pos (Nat.two_pow_pos _) (by omega)

theorem size (i m : Nat) :
    pin (commands i m)=2559+713*↑(countTo i m) ∧
    Restart.delay (commands i m)+15*countTo i m=endAt i m := by
  have e := length (positive i m)
  unfold commands pin endAt
  omega

theorem exactTime (i m : Nat) (a b : Bool) :
    instant i m a b=visit (commands i m) i a b (m+1) := by
  rw [instant,←(size i m).2];rfl

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
