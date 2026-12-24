import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedCash

/-!
The observer has no parameter describing a residue line. The first low of
the scan releases a single fixed-offset halt test. For a loaded row, the
bounded instruction and the new value are exactly the two later lows.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

open Flow.Paths

variable {M : Machine} {G i k j n a d r : Nat} {x : Row}

def First (b : Nat → Bool) (k : Nat) := b k=false ∧ ∀t<k,b t=true

theorem earliest {b : Nat → Bool} (u : ∀t≤i,b t=(t != i)) :
    First b k ↔ k=i := by
  constructor
  · rintro ⟨v,w⟩
    by_cases l : k<i
    · have t := u k (by omega)
      simp [v,show k≠i by omega] at t
    by_cases g : i<k
    · have t := u i (by omega)
      simp [w i g] at t
    omega
  rintro rfl
  constructor
  · simpa using u k (by omega)
  intro t l
  rw [u t (by omega)]
  simp only [bne_iff_ne];omega

def opening (x : Row) (G k : Nat) :=
  First (fun t => tap x (test G t)) k

def command (x : Row) (G k j : Nat) :=
  j ≤ G ∧ First (fun t => tap x (code G k t)) j

def result (x : Row) (G d a r k n : Nat) :=
  First (fun t => tap x (output G d a r k t)) n

def alarm (x : Row) (G : Nat) :=
  ∃k, opening x G k ∧ tap x (code G k 1)=false

def Reads (x : Row) (G d k j n : Nat) :=
  opening x G k ∧ command x G k j ∧ result x G d (action d j) (k%d) k n

theorem found (h : Fits M G) (f : Live x M G i) :
    opening x G k ↔ k=i := earliest fun _ l => index h f l

theorem issued (h : Fits M G) (f : Live x M G i) :
    command x G i j ↔ j=opcode M i+1 := by
  rw [command,earliest (i:=opcode M i+1) (fun _ l => instruction h f l)]
  have := (bounded h i).2.1
  omega

theorem reads (h : Fits M G) (f : Live x M G i) :
    Reads x G M.d k j n ↔ k=i ∧ j=opcode M i+1 ∧ n=M.next i := by
  rw [Reads,found h f]
  by_cases l : k=i
  · subst k
    rw [issued h f]
    by_cases e : j=opcode M i+1
    · subst j
      rw [(order M i).1,result,earliest (i:=M.next i) (fun _ l => value h f l)]
    simp [e]
  simp [l]

theorem stops (h : Fits M G) (f : Live x M G i) : alarm x G ↔ M.done i := by
  simp only [alarm,found h f,exists_eq_left,instruction h f (j:=1) (by omega),
    bne_eq_false_iff_eq,eq_comm (a:=1), (order M i).2]

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
