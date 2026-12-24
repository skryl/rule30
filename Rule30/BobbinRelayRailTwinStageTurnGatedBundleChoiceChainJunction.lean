import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDispatchBoard

/-!
A common live-frame invariant for rear dispatch and the recurring table.
The return encoding keeps d times the current argument at the front.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Junction
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded channels weight payment)
open Flow.Paths (Point tap localStep)

variable {M : Machine} {x : Row} {G d A i k y j : Nat}

def pace (G d : Nat) := scale G+d
def mark (G A k : Nat) := beat G k (A*k)
def repeatable (x : Row) (M : Machine) (G i : Nat) := Balanced.Active x M G (M.d*i)

def aligned (u : Flow.Program) (M : Machine) (G A i y j : Nat) :=
  ∀r, Balanced.base G i≤r →
    Flow.state u j r=Flow.state (bank M G) 0 r ∧
    y+Flow.earned u j r+scale G*i=A*i+Flow.earned (bank M G) 0 r ∧
    Tag.Return.fuel u r=Tag.Return.fuel (bank M G) r ∧
    Flow.after u r=Flow.after (bank M G) r

def Runs (x : Row) (M : Machine) (G A i : Nat) :=
  ∃f n B y j u,Supports f n B y j ∧ x=Flow.row f n B j u ∧ aligned u M G A i y j

theorem starts (h : Room M G) (g : 2≤G) (i : Nat) :
    Runs (Dispatch.start M G i) M G (Dispatch.charge G) i := by
  refine ⟨_,_,_,_,_,_,Joint.load (Dispatch.charge G*i) (Balanced.base G i),rfl,?_⟩
  intro r l
  obtain ⟨a,b,c⟩ := Dispatch.aligned h g l
  exact ⟨a,by rw [Nat.add_assoc,b],c,Dispatch.past M l⟩

theorem resumes (p : repeatable x M G i) : Runs x M G (pace G M.d) i := by
  obtain ⟨f,n,B,v,rfl⟩ := p
  refine ⟨_,_,_,_,_,_,v,rfl,?_⟩
  intro r _
  exact ⟨rfl,by rw [pace,Nat.add_mul];omega,rfl,rfl⟩

theorem scanning (h : Room M G) (p : repeatable x M G i) (l : k≤i) :
    tap x (mark G (pace G M.d) k)=(k != i) := by
  obtain ⟨f,n,B,v,rfl⟩ := p
  have t := (Flow.screen v (bank M G) (Balanced.base G k)).1
  have le := Nat.mul_le_mul_left M.d l
  rw [(Balanced.complete h k).2.1] at t
  have w := t (pace G M.d*k) (by rw [pace,Nat.add_mul];omega)
  rw [Flow.front,(Balanced.span h k).1,(Balanced.span h k).2] at w
  refine Eq.trans w ?_
  apply Bool.eq_iff_iff.mpr
  rw [pace,Nat.add_mul]
  simp only [bne_iff_ne]
  constructor
  · intro e a;subst i;omega
  intro e a
  exact e (Nat.eq_of_mul_eq_mul_left M.pos (by omega))

def trigger (x : Row) (G d k : Nat) :=
  Charged.First (fun t => tap x (mark G (pace G d) t)) k

theorem located (h : Room M G) (p : repeatable x M G i) :
    trigger x G M.d k ↔ k=i := Charged.earliest (fun _ l => scanning h p l)

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
