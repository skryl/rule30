import Rule30.TrackSpoolSpindlePortalShade

/-!
One receiver for every incoming pulse count. The timing into the
next stage is fixed. After 60 ticks the next tape is exactly the
supplied continuation, and the encoded count is unchanged. The new
marker contains the count parity XOR the receiver phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
variable {x s : Tape} {n i j : Nat} {a b : Bool}

def load (a : Bool) (s : Tape) :=
  Rec.concat (plate a).testBit 89 (Repeat.unscan (train carrier [] 4) s)
def signal (i : Nat) (a : Bool) := (train carrier [] i).reverse ++ mark a

theorem issue (l : 2≤n) (w : Window x n 89 (plate a).testBit)
    (h : Primed x n pulse (15*i) (Turn.lead b)) :
    Future x (n+89) (signal (i+4) (phase a i)) := by
  induction i generalizing x a with
  | zero =>
    rw [show phase a 0=a by cases a <;> rfl]
    exact depart l w h.mark
  | succ i ih =>
    obtain ⟨p,u,t⟩ := advance l w h
    have z := ih u t
    have r := p.join z
    rw [signal,show i+1+4=i+4+1 by omega,append_train,List.reverse_append,
      show (train carrier [] 1).reverse=clock by rfl,List.append_assoc,nextPhase]
    exact r

theorem receive (p : Future x n (signal i a)) (u : trace x n 4=carrier.take 4) :
    Primed x n carrier (15*i) (mark a) := by
  obtain ⟨t,m⟩ := Live.split p
  have g : carrier.length=15 := rfl
  have e : (train carrier [] i).length=15*i := by rw [train_len,g];simp
  rw [At,e] at t
  rw [e] at m
  refine ⟨g,u,?_,m⟩
  rw [past,part,show 15*i%15=0 by omega,show 15*i/15=i by omega]
  exact t

theorem issued (l : 2≤n) (w : Window x n 89 (plate a).testBit)
    (h : Primed x n pulse (15*i) (Turn.lead b)) :
    Primed x (n+89) carrier (15*(i+4)) (mark (phase a i)) :=
  receive (issue l w h) ((w.sweep h.incoming).trans (history a))

theorem split (p : Future x n (signal (i+4) a)) :
    trace (steps x 60) n 60=train carrier [] 4 ∧
    Future (steps x 60) n (signal i a) := by
  rw [signal,append_train,List.reverse_append,List.append_assoc] at p
  exact Live.split p

theorem forward (l : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead b))
    (d : drop x n=load a s) :
    Primed (steps x 60) (n+89) carrier (15*i) (mark (phase a i)) ∧
    drop (steps x 60) (n+89)=s := by
  obtain ⟨w,u⟩ := Stage.unpack d
  obtain ⟨g,p⟩ := split (issue l w h)
  refine ⟨receive p ?_,?_⟩
  · have t : At (steps x 60) (n+89) (carrier.take 4++(train carrier [] 4).drop 4) := g
    exact (At.take t).1
  rw [Repeat.before,g,u,Repeat.packed]

end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
