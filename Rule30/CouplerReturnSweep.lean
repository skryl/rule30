import Rule30.CouplerReturn

/-! An arbitrary number of halvings leads to a true-phase tape
of even length. Odd indices of that tape contain one selected
bit and q zeros, independently of all unselected inputs. -/
namespace Rule30.Coupler.Return
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxHeartbeats 470000
set_option exponentiation.threshold 640
set_option maxRecDepth 10000
set_option Elab.async false

variable {P w : Word} {q h : Nat} {b : Bool}

def plate (v : Word) (q : Nat) (b : Bool) :=
  v.length=2*q+2 ∧ ∀ i,i<q+1 → v[2*i+1]?=some (if i=0 then b else false)

theorem sweep (P : Word) (x : Reads w q h b) :
    ∃ v, (machine P).state (false,w) (h+1)=(true,v) ∧ plate v q b := by
  obtain ⟨u,d,e,f⟩ := Track.down P w h (4*q+3) x.1
  refine ⟨thin u,?_,by rw [Track.thin_length,e];omega,?_⟩
  · rw [Machine.state,d,Track.halve,e,show (4*q+3)%2=1 by omega];rfl
  intro i a
  rw [Track.thin_at,f,show 2*(2*i+1)=4*i+2 by omega]
  exact x.2 i a

theorem decides (P : Word) (x : Reads w q h b) :
    (machine P).state (false,w) (h+2)=(true,Track.emit P b++List.replicate q false) := by
  obtain ⟨v,e,z⟩ := sweep P x
  rw [Machine.state,e,Track.substitute,thinAt z.1 z.2,feed,z.1,show (2*q+2)%2=0 by omega]
  rfl

theorem active (g : Shape P q) (x : Reads w q h true) (n : Nat) :
    (machine P).state (false,w) (h+2+n)=(true,ring P q) := by
  rw [Machine.advance,decides P x]
  exact forever g n

theorem result (g : Shape P q) (x : Reads w q h b) :
    Stops (machine P).compile (false,w) ↔ b=false := by
  rw [Track.shifted (machine P) (false,w) (h+2),decides P x]
  cases b
  · exact iff_of_true (Track.zeros P true (q+1)) rfl
  exact iff_of_false (cycles g) (by decide)

theorem fixed (g : Shape P q) (h : Nat) (b : Bool) :
    Stops (machine P).compile (false,seed q h b) ↔ b=false :=
  result g (choice q h b)

theorem steady (g : Shape P q) : plate (ring P q) q true := by
  constructor
  · rw [ring,List.length_append,List.length_replicate,g.1];omega
  intro i l
  rw [g.2 _ l]
  by_cases e : i=0 <;> simp [e]

end Rule30.Coupler.Return
