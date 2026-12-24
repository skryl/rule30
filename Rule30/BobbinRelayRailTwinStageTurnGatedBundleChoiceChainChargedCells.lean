import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainCharged

/-!
The same three tracks decode every table of the specified format.
One cell reports halting. The opcode is bounded. The second record
adds the branch's actual constant to the entire unbounded quotient.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

open Tag.Return.Needle

variable {M : Machine} {G i k j n : Nat} {x : Row}

def speed (G : Nat) := 4*G+1
def step (d : Nat) := 2*d+2
def clock (G d : Nat) := G*(step d+2)

def test (G k : Nat) := stamp G (2*k) (speed G*k)
def code (G k j : Nat) := entry G (2*k) (speed G*k+j)
def word (G d k n : Nat) := entry G (step d*k+1) (clock G d*k+G+d+d*n)

theorem startCell (h : Fits M G) (f : Live x M G i) (k z : Nat)
    (l : z≤factor G*i+G*k) :
    Flow.Paths.tap x (stamp G k z)=(z != factor G*i+G*k) := by
  obtain ⟨y,m,B,p,rfl⟩ := f
  have u := (Flow.screen p (stock M G) (Tag.Return.start G k)).1
  unfold stock at u
  rw [(Tag.Return.every (room h) (width M) k).2.1] at u
  have v := u z l
  rw [Flow.front,(Tag.Return.boundary (room h) (width M) k).1,
    (Tag.Return.boundary (room h) (width M) k).2] at v
  exact v

theorem centerCell (h : Fits M G) (f : Live x M G i) (k z : Nat)
    (l : z≤factor G*i+(G*k+(record M (k%(2*M.d))+1))) :
    Flow.Paths.tap x (entry G k z)=(z != factor G*i+(G*k+(record M (k%(2*M.d))+1))) := by
  obtain ⟨y,m,B,p,rfl⟩ := f
  have u := (Flow.screen p (stock M G) (Tag.Return.start G k+G)).1
  unfold stock at u
  rw [(Tag.Return.middle (room h) (width M) k).2.1] at u
  have v := u z l
  rw [Flow.front,(Tag.Return.center (room h) (width M) k).1,
    (Tag.Return.center (room h) (width M) k).2] at v
  apply Eq.trans _ v
  dsimp only [Flow.Paths.tap,entry,stamp,slab,Flow.Paths.join]
  congr 1 <;> omega

theorem rate (G i : Nat) : speed G*i=factor G*i+G*(2*i) := by
  unfold speed factor
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 4 G i,Nat.mul_assoc 2 G i,
    ←Nat.mul_assoc G 2 i,Nat.mul_comm G 2,Nat.mul_assoc 2 G i]
  omega

theorem index (h : Fits M G) (f : Live x M G i) (l : k≤i) :
    Flow.Paths.tap x (test G k)=(k != i) := by
  have t := Nat.mul_le_mul_left (factor G) l
  rw [test,startCell h f _ _ (by rw [rate];omega),rate]
  apply Bool.eq_iff_iff.mpr
  by_cases e : k=i
  · subst k;simp
  have a := Nat.mul_lt_mul_of_pos_left (show k<i by omega) (show 0<factor G by unfold factor;omega)
  simp only [bne_iff_ne];omega

theorem instruction (h : Fits M G) (f : Live x M G i) (l : j≤opcode M i+1) :
    Flow.Paths.tap x (code G i j)=(j != opcode M i+1) := by
  rw [code,centerCell h f _ _ (by rw [(paired M i).1,rate];omega),(paired M i).1,rate]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne];omega

theorem due (M : Machine) (G i : Nat) :
    factor G*i+(G*(step M.d*i+1)+(record M ((step M.d*i+1)%(2*M.d))+1))=
      clock G M.d*i+G+M.d+M.d*(i/M.d+(line M i).b) := by
  have e : step M.d*i+1=(2*i+1)+2*M.d*i := by rw [step,Nat.add_mul];omega
  rw [show (step M.d*i+1)%(2*M.d)=(2*i+1)%(2*M.d) by rw [e,Nat.add_mul_mod_self_left],
    (paired M i).2,clock,factor,Nat.add_mul (2*G),Nat.mul_assoc 2 G i,Nat.one_mul,
    Nat.mul_succ G, Nat.mul_assoc G (step M.d+2) i,Nat.add_mul (step M.d),
    Nat.mul_add G (step M.d*i),←Nat.mul_assoc G 2 i,Nat.mul_comm G 2,Nat.mul_assoc 2 G i]
  have t := amount M i
  rw [Nat.mul_succ] at t
  omega

theorem addition (h : Fits M G) (f : Live x M G i) (l : n≤i/M.d+(line M i).b) :
    Flow.Paths.tap x (word G M.d i n)=(n != i/M.d+(line M i).b) := by
  have a := Nat.mul_le_mul_left M.d l
  rw [word,centerCell h f _ _ (by rw [due];omega),due]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  by_cases e : n=i/M.d+(line M i).b
  · rw [e];simp
  have t := Nat.mul_lt_mul_of_pos_left (show n<i/M.d+(line M i).b by omega) M.pos
  omega

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
