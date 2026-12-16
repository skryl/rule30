import Rule30.QueueDialDawnGlyph

/-! Every eastern mark in the 13-cell aperture is exactly the locally evolving period-12 field throughout the enabled window. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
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
variable (p : CTS.Program) (w : Word) (n d : Nat)

theorem east (u j : Nat) (l : block (pad p w) d+u<block (pad p w) (d+1)) :
    spot (seed p w) (block (pad p w) d+u) j=(clock w).row (offset w+u) (-↑d+↑j) := by
  have ge : base w+d≤(pad p w+d)*(pad p w+d) := by
    have m : 1≤pad p w+d := by unfold pad;omega
    have f := Nat.le_mul_of_pos_left (pad p w+d) m
    have g := ample p w
    unfold needed at g;omega
  obtain ⟨k,e⟩ : 2^(base w+d)∣block (pad p w) d := Nat.pow_dvd_pow 2 ge
  rw [show block (pad p w) (d+1)=B (pad p w+d+1) by unfold block;rw [Nat.add_assoc]] at l
  let t := block (pad p w) d+u
  have h : Penta.Path.lag t=pad p w+d := Penta.Path.focus (Nat.le_add_right ..) l
  change spot (seed p w) t j=_
  rw [spot,Penta.Path.site,h,shifted,show ↑t-↑(pad p w+d:Nat)+↑j+↑(pad p w)= -↑d+↑j+↑t by omega,
    ←frame,←unit]
  unfold t
  rw [Nat.add_comm (block _ _) u,e,←Nat.add_assoc (offset w) u]
  have g := west w d
  exact (clock w).periodic _ _ k _ (by omega)


variable (b : Bool) (v : Word) (g : mask w=false) (y : flow p w n=b::v)
  (l : first w n≤d) (r : d≤target w n) (u : Nat) (hu : u≤n+28)
include g y l r hu

theorem eastern (e : Bool) (j : Nat) (j₀ : 0<j) (j₁ : j≤12) :
    spot (seed p w) (mark p w n d+front w n*lapsAt e+u) j =
      wheel u (phase (-↑d)+stepBy j) := by
  have f := far w n
  have z : n<d := by omega
  let q := clock w
  let i := rank w n+1
  let k := factor b e v
  have h : mark p w n d+front w n*lapsAt e+u = block (pad p w) d+(u+2^i*k) := by
    have c : age p w n+front w n*lapsAt e=2^i*k := measured p w n b v g y e
    unfold mark;omega
  have t := window p w n d z e u hu
  rw [h] at t
  have d₀ : offset w=0 := by rw [offset,g];rfl
  have key₀ : -↑(target w n)=q.tap i := key w n
  have upper : q.tap i< -↑d+↑j := by omega
  rw [h,east p w _ _ _ t,d₀,Nat.zero_add,q.periodic _ _ _ _ upper]
  rw [Clock.row,show q.P=1 from rfl,Nat.one_mul]
  change frame (initial w) u _=_
  rw [boundary _ _ (western w) _ _ (by omega),Int.sub_zero,cycles,rotation]

theorem stamp (e : Bool) :
    glyph (seed p w) (mark p w n d+front w n*lapsAt e+u)=
      ((decide (d=target w n) && (b==e)) && decide (u%68=stampAt (phase (-↑d)))) := by
  have h := dual p w n d b v g y l r e u hu
  unfold listen trace at h
  have f := eastern p w n d b v g y l r u hu e
  rw [glyph,h,←unique,rhythm,bars,bars,f 12 (by decide) (by decide),f 1 (by decide) (by decide),
    f 3 (by decide) (by decide),f 4 (by decide) (by decide),f 6 (by decide) (by decide),
    f 7 (by decide) (by decide)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
