import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReader

/-!
One input-independent three-cell plate at the western tip.
The plate leaves a unary front read and emits the next command
at the same port with a period of thirty ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Reader

variable {x : Tape} {n i j B r : Nat} {f : Tape → Tape}

def wire (B : Nat) : Tape :=
  fillTrace Double.phase (word (odd (B+19))).testBit

def row (f : Tape → Tape) (n B : Nat) :=
  Double.config (f (wire B)) n

def time (B k : Nat) := 313+15*B+15*k
def slot (B r : Nat) := time B (2*r)+8
def bit (y : Row) (B k : Nat) :=
  Rule30.run y (time B k) (↑(time B k)+1)
def packet (y : Row) (B r z : Nat) :=
  Rule30.run y (slot B r) (↑(slot B r)-↑z)

theorem exposed (p : Supports f n B i j) :
    (∀m,row f n B (-↑(3+m : Nat))=false) ∧
    ∀z>↑(n+407 : Nat),row f n B z=false := by
  have g := (p (wire B)).supply
  have d := (Stage.unpack g).2
  rw [wire,Repeat.unpacked] at d
  constructor
  · intro m
    rw [row,Double.config,RingScan.row,if_neg (by omega),
      show (-(-↑(3+m : Nat)-↑(n+407 : Nat)):Int).toNat=n+130+277+(3+m) by omega]
    change drop (f (wire B)) (n+130+277) (3+m)=_
    rw [wire,d]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show word (odd (B+19))<2^3 by unfold word;split <;> decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  intro z l
  rw [row,Double.config,RingScan.row,if_pos (by omega)]

theorem entered (p : Supports f n B i j) :
    let y := steps (f (wire B)) 28
    Primed y (n+407) pulse (15*(B+19+i)) (lead (j != 0)) ∧
    ready y (n+407) (odd (B+19)) := by
  obtain ⟨t,e⟩ := (p (wire B)).toInput.toLoaded.crossing
  rw [show B+i+19=B+19+i by omega] at t
  refine ⟨t.forward,?_⟩
  intro u l
  change drop (steps (f (wire B)) 28) (n+407) u=_
  rw [e,wire,Repeat.many_ok]
  have z : Repeat.manyBits Double.phase (word (odd (B+19)))%2^3=word (odd (B+19)) := by
    cases odd (B+19) <;> decide +kernel
  have w := congrArg (fun a : Nat => a.testBit u) z
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] using w

theorem front (p : Supports f n B i j) (l : r≤i) :
    bit (row f n B) B r=(r != i) := by
  have h := sample (j:=B+19) (a:=⟨i,j != 0⟩) (by omega) (entered p).1
  have v := h.1 r l
  change steps (steps (f (wire B)) 28) (15*(B+19)+15*r) (n+407-1)=(r != i) at v
  rw [←steps_add,show 28+(15*(B+19)+15*r)=time B r by unfold time;omega,←run_eq] at v
  dsimp only [atTime,Cascade.frame] at v
  rw [bit,row,Double.translate,←v]
  congr 1 <;> omega

theorem read (p : Supports f n B i j) (l : 2*r≤i) (z : Nat) (v : z<3) :
    packet (row f n B) B r z=(outcome (2*r==i) (j != 0)).testBit z := by
  obtain ⟨h,u⟩ := entered p
  have w := extract h u l z v
  rw [←steps_add,show 28+(15*(B+19+2*r)+8)=slot B r by unfold slot time;omega,←run_eq] at w
  dsimp only [atTime,Cascade.frame] at w
  rw [packet,row,Double.translate,←w]
  congr 1 <;> omega

end Reader

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
