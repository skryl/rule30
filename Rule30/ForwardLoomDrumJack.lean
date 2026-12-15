import Rule30.ForwardLoomWeaveScore

/-!
Two 651-cell cold bridges, each with the same entering and leaving
clock phases. The first input sets the bridge outside one socket.
The second input sets the socket alone. Equal inputs keep the cold
clock. Unequal inputs transmit the second bit as a travelling pulse.
-/
namespace Rule30.ForwardLoom.Drum
open HiddenTile Weave
open Ruler (frame)
set_option exponentiation.threshold 2048

def plate : Bool → Nat
  | false => 0x2d5d84adbdc243e7c8c2031ad519b8c04e9219225df1e95c537f883d64b76af9816cf64ea6521aff445c2fd63e4adba876ef886afc81f839bdfa6c309df80b3e1f5ad58f659d7642a4d6125e5d63eb1f8be
  | true => 0x52578110b1e4f7a40a739a8b072cf9e44fa74489d8e69084919798435812be59959bca84c89aea5b9328ca41780adba876ef886afc81f839bdfa6c309df80b3e1f5ad58f659d7642a4d6125e5d63eb1f8be

def jack (a b : Bool) :=
  (plate a % 2^301) + 2^301*((!b).toNat+2*(plate a >>> 302))

theorem socket (a b : Bool) (r : Nat) :
    (jack a b).testBit r=if r=301 then !b else (plate a).testBit r := by
  by_cases e : r=301
  · subst r; cases a <;> cases b <;> decide +kernel
  rw [if_neg e,jack,Nat.add_comm,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide : 0<2^301))]
  split
  · rename_i h
    rw [Nat.testBit_mod_two_pow]
    simp [h]
  · rw [Nat.add_comm,Nat.testBit_two_pow_mul_add (i:=1) _
      (by cases b <;> decide : (!b).toNat<2^1),if_neg (by omega),
      Nat.testBit_shiftRight]
    rw [show 302+(r-301-1)=r by omega]

def latency (s : Bool) := if s then 219 else 227

def fly (a b : Bool) : Nat → Nat
  | 0 => jack a b
  | t+1 => tick (2^651*pair (4+t)+fly a b t)%2^651

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem clear (a b : Bool) (t : Nat) : fly a b t < 2^651 := by
  cases t with
  | zero => cases a <;> cases b <;> decide +kernel
  | succ t => rw [fly];exact Nat.mod_lt _ (by decide)

theorem cold (a : Bool) :
    fly a a 34=fly a a 0 ∧ ∀ t : Fin 34, fly a a t.val%4=pair (13+t.val) := by
  cases a <;> decide +kernel

theorem repeated (a : Bool) (t : Nat) : fly a a (t+34)=fly a a t := by
  induction t with
  | zero => exact (cold a).1
  | succ t ih =>
    rw [show t+1+34=t+34+1 by omega,fly,ih,fly,pair,
      show (4+(t+34))%34=(4+t)%34 by omega]
    rfl

theorem quiet (a : Bool) (t : Nat) : fly a a t%4=pair (13+t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t<34
    · exact (cold a).2 ⟨t,h⟩
    have z := repeated a (t-34)
    rw [show t-34+34=t by omega] at z
    rw [z,ih _ (by omega),pair,show (13+(t-34))%34=(13+t)%34 by omega]
    rfl

theorem fire (b : Bool) :
    (13+latency b)%34=phase b%34 ∧
    fly (!b) b (latency b)%2^34=tip b ∧
    ∀ t : Fin (latency b), fly (!b) b t.val%4=pair (13+t.val) := by
  cases b <;> decide +kernel

def Jack (x : Row) (j : Int) (a b : Bool) :=
  Strip x j 651 (jack a b) ∧ ∀ t, Strip (frame x t) (j+651) 2 (pair (4+t))

variable {x : Row} {j : Int} {a b : Bool}

theorem Jack.go (h : Jack x j a b) (t : Nat) :
    Strip (frame x t) j 651 (fly a b t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h.1
  | succ t ih =>
    have v : Strip (frame x t) (j+651-↑(651:Nat)) 651 (fly a b t) := by
      rw [show j+651-↑(651:Nat)=j by omega]; exact ih
    have z := (Pace.join v (h.2 t) (clear a b t)).next
    rw [show j+651-↑(651:Nat)=j by omega] at z
    exact z.trim (by decide) rfl

theorem Jack.equal (h : Jack x j a a) (t : Nat) :
    Strip (frame x t) j 2 (pair (13+t)) :=
  (h.go t).trim (by decide) (quiet a t)

theorem Jack.before (h : Jack x j (!b) b) {t : Nat} (u : t<latency b) :
    Strip (frame x t) j 2 (pair (13+t)) :=
  (h.go t).trim (by decide) ((fire b).2.2 ⟨t,u⟩)

theorem Jack.release (h : Jack x j (!b) b) :
    pulse (frame x (latency b)) j b :=
  (h.go _).trim (by decide) (fire b).2.1

end Rule30.ForwardLoom.Drum
