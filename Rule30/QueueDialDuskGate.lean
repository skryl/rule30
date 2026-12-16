import Rule30.QueueDialDuskShared

/-! The two relevant cells in one row are twelve sites apart. Every rejected sufficiently western candidate has equality at the early sample. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

def neighbor (x : Row) (t : Nat) := run x t (Penta.Path.site t+12)
def gate (x : Row) (t : Nat) := T x t ^^ neighbor x t

variable (p : CTS.Program) (w : Word) (n d : Nat)

theorem east (u : Nat) (l : block (pad p w) d+u<block (pad p w) (d+1)) :
    neighbor (seed p w) (block (pad p w) d+u)=(clock w).row (offset w+u) (-↑d+12) := by
  have ge : base w+d≤(pad p w+d)*(pad p w+d) := by
    have m : 1≤pad p w+d := by unfold pad;omega
    have f := Nat.le_mul_of_pos_left (pad p w+d) m
    have g := ample p w
    unfold needed at g;omega
  obtain ⟨k,e⟩ : 2^(base w+d)∣block (pad p w) d := Nat.pow_dvd_pow 2 ge
  rw [show block (pad p w) (d+1)=B (pad p w+d+1) by unfold block;rw [Nat.add_assoc]] at l
  let t := block (pad p w) d+u
  have h : Penta.Path.lag t=pad p w+d := Penta.Path.focus (Nat.le_add_right ..) l
  change neighbor (seed p w) t=_
  rw [neighbor,Penta.Path.site,h,shifted,show ↑t-↑(pad p w+d:Nat)+12+↑(pad p w)= -↑d+12+↑t by omega,
    ←frame,←unit]
  unfold t
  rw [Nat.add_comm (block _ _) u,e,←Nat.add_assoc (offset w) u]
  have g := west w d
  exact (clock w).periodic _ _ k _ (by omega)

def earlyAt := mark p w n d+front w n*4

theorem skyPeriod (i : Int) : sky (i+12)=sky i := by
  unfold sky;congr 1;apply Fin.ext;simp only [phase];omega

theorem many (live : flow p w n≠[]) : ∃z,age p w n+front w n*4=2^(rank w n+1)*z := by
  cases y : flow p w n with
  | nil => exact False.elim (live y)
  | cons b v =>
    let c := b ^^ part (mask w) n
    let z := veil (mask w) (n+1) v
    refine ⟨5+c.toNat+4*body z,?_⟩
    rw [age,release,y,show veil (mask w) n (b::v)=c::z from rfl,body,doubles,front,
      Nat.mul_comm 2 (2^rank w n),Nat.mul_assoc,←Nat.mul_add]
    congr 1;omega

variable (live : flow p w n≠[]) (westerly : 81≤d) (old : n<d)
include live westerly old

theorem neighborBit (l : d≤target w n) :
    neighbor (seed p w) (earlyAt p w n d)=(sky (-↑d) ^^ mask w) := by
  have f := inside p w n d old
  have h := key w n
  have g : (clock w).tap (rank w n+1)< -↑d+12 := by unfold tap at h;omega
  obtain ⟨z,e⟩ := many p w n live
  rw [earlyAt,mark,Nat.add_assoc,east p w d _ (by unfold mark at f;omega),e,
    (clock w).periodic _ _ _ _ g,root,bias _ _ (by omega),skyPeriod]

theorem quiet (l : d<target w n) : gate (seed p w) (earlyAt p w n d)=false := by
  have h := key w n
  have g : (clock w).tap (rank w n+1)< -↑d := by unfold tap at h;omega
  obtain ⟨z,e⟩ := many p w n live
  rw [gate,neighborBit _ _ _ _ live westerly old (Nat.le_of_lt l)]
  change (stream p w (earlyAt p w n d) ^^ _)=false
  rw [earlyAt,sample _ _ _ _ old _ (by omega),e,(clock w).periodic _ _ _ _ g,
    root,bias _ _ (by omega),Bool.xor_self]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
