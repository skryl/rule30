import Rule30.BobbinRelayRailTwentyThreeSwitchDecide

/-!
Choose the first gap that will ever cause an alarm. The immediately
shorter gap stays quiet forever. A single initial cell separates the
two. Both start from the same array with the same periodic exteriors.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Switch
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth
open Fifteen.Branch.Pick.Short
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
open Ruler (frame)
open Transit.Panel (Matches)
variable {x y : Row} {p j : Int} {a : Data} {k r d t : Nat}

structure Sensor where
  depth : Nat
  test : Test
  localize : Local depth test

def edge (s : Sensor) (k : Nat) (a : Data) (n : Nat) :=
  cutoff s.depth s.test k a (2*n+1)-1

def pin (s : Sensor) (k : Nat) (a : Data) (n : Nat) : Int :=
  ↑(start k+edge s k a n:Nat)

def input (s : Sensor) (k : Nat) (a : Data) (n : Nat) (b : Bool) :=
  gap k a (edge s k a n+b.toNat)

variable {s : Sensor} {n : Nat}

structure Armed (s : Sensor) (k : Nat) (a : Data) (n : Nat) : Prop where
  normal : ¬runs s.test (board 0 a)
  broken : ∃t≤n,atTime s.test (clip k a) t=true

theorem Armed.pair (h : Armed s k a n) :
    runs s.test (input s k a n true) ∧ ¬runs s.test (input s k a n false) := by
  obtain ⟨t,l,e⟩ := h.broken
  have b : runs s.test (gap k a (2*n+1)) :=
    ⟨t,(s.localize (fun j _ u => bridge (by omega) k a j u)).trans e⟩
  have r := threshold s.localize h.normal b
  dsimp only at r
  rw [input,input,edge,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,Nat.sub_add_cancel r.1]
  exact ⟨r.2.2.1,r.2.2.2 _ (by omega)⟩

theorem Armed.outcome (h : Armed s k a n) (b : Bool) :
    runs s.test (input s k a n b) ↔ b=true := by
  cases b
  · simp [h.pair.2]
  · simp [h.pair.1]

theorem sole (s : Sensor) (k : Nat) (a : Data) (n : Nat) (i : Int)
    (l : i≠pin s k a n) : input s k a n true i=input s k a n false i :=
  adjacent _ _ _ i l

theorem Armed.bit (h : Armed s k a n) (b : Bool) :
    input s k a n b (pin s k a n)=(!b) := by
  have e : input s k a n true (pin s k a n)=false := by
    rw [input,gap,if_pos (by unfold pin;rw [Bool.toNat_true];omega)]
  cases b with
  | true => exact e
  | false =>
    change input s k a n false (pin s k a n)=true
    apply (by decide : ∀d : Bool, (d=false → False) → d=true) _
    intro z
    have g : input s k a n true=input s k a n false := by
      funext i
      by_cases l : i=pin s k a n
      · rw [l,e,z]
      exact sole _ _ _ _ _ l
    exact h.pair.2 (g ▸ h.pair.1)

theorem Armed.recurrent (h : Armed s k a n) :
    ∃t p : Nat,0<p ∧ ∀m,atTime s.test (input s k a n true) (t+p*m)=true := by
  obtain ⟨t,g⟩ := h.pair.1
  exact ⟨t,span k (edge s k a n+1) s.depth,
    Nat.mul_pos (by decide) (Nat.two_pow_pos _),
    fun m => (timed s.localize _ _ _ t m).trans g⟩

theorem surround (s : Sensor) (k : Nat) (w : List Bool) (n : Nat) (b : Bool) :
    (∀j, pin s k (store w) n<j →
      input s k (store w) n b j=board 0 (fun _ => false) j) ∧
    ∀j : Int, j< -372*↑w.length → input s k (store w) n b j=board 0 (fun _ => false) j := by
  constructor
  · intro j e
    unfold pin at e
    rw [input,gap,if_neg (by cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega)]
    rw [board,board,if_pos (by omega),if_pos (by omega)]
  intro j e
  rw [input,gap,if_neg (by omega)]
  exact ((finite 0 w).2 j (by omega)).1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Switch
