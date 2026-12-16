import Rule30.QueueDialGongFirst

/-! One direct raw cell at a release gives the bit. Deletion is the very first subsequent return of the next fixed template. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed

local notation "unitClock" => Portico.unit

variable (q : Clock) (j : Nat) (b : Bool) (w : Word)

theorem head : exposes q j (q.row (release j (b::w)))=b := by
  have a : release j (b::w)=2^(j+1)*(3+b.toNat+4*body w) := by
    rw [release,body,Nat.pow_succ,Nat.mul_assoc]
    congr 1;omega
  have f := q.stride 0 (j+1) (3+b.toNat+4*body w)
  rw [Nat.zero_add,q.zero] at f
  rw [exposes,a,f]
  cases b <;> cases q.x (q.tap (j+1)) <;> simp <;> omega

theorem waitGap :
    0<release (j+3) w-release j (b::w) ∧
    release (j+3) w-release j (b::w)≤2^(j+4) := by
  have g : release j (b::w)+2^j*(10-2*b.toNat)=release (j+3) w := by
    rw [release,release,body,Nat.pow_add,show 2^3=8 from rfl,Nat.mul_assoc,←Nat.mul_add]
    congr 1;cases b <;> simp <;> omega
  rw [←g,Nat.add_sub_cancel_left,Nat.pow_add,show 2^4=16 from rfl]
  exact ⟨Nat.mul_pos (Nat.two_pow_pos _) (by cases b <;> decide),Nat.mul_le_mul_left _ (by omega)⟩

theorem returns : 2^(j+4)∣release (j+3) w := by
  refine ⟨body w/2+1,?_⟩
  rw [release,show j+4=j+3+1 from rfl,Nat.pow_succ _ (j+3),Nat.mul_assoc]
  congr 1
  have := twice w;omega

theorem pop (z : q.P=1) (t : Nat) :
    first q (j+4) (q.row (release j (b::w))) q.x t ↔
    release j (b::w)+t=release (j+3) w := by
  let d := release (j+3) w-release j (b::w)
  have y := waitGap j b w
  have h : release j (b::w)+d=release (j+3) w := by unfold d;omega
  have g : first q (j+4) (q.row (release j (b::w))) q.x d :=
    (base q z ..).mpr ⟨y.1,y.2,by rw [h];exact returns ..⟩
  constructor
  · intro f
    rcases Nat.lt_trichotomy t d with l|l|l
    · have u := g.2.2 _ f.1 l;rw [f.2.1] at u;contradiction
    · rw [l,h]
    have u := f.2.2 _ g.1 l;rw [g.2.1] at u;contradiction
  intro f
  rw [show t=d by omega];exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
