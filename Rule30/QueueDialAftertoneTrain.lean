import Rule30.QueueDialAftertoneView

/-! All sample positions of arbitrarily long trains admit a common counterfeit displacement for every fixed positive modulus. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aftertone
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

local notation "beginAt" => Quadrant.instant
local notation "dateAt" => Quadrant.beat
local notation "pointAt" => Quadrant.point
local notation "slots" => Quadrant.count


theorem splitMod (M : Nat) (p : 0<M) :
    ∃a d,M=2^a*d ∧ d%2=1 ∧ a≤M ∧ d≤M := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases y : M%2=1
    · exact ⟨0,M,by simp,y,by omega,by omega⟩
    obtain ⟨a,d,e,b,q,r⟩ := ih (M/2) (by omega) (by omega)
    exact ⟨a+1,d,by rw [Nat.pow_succ',Nat.mul_assoc];omega,b,by omega,by omega⟩

variable (p : CTS.Program) (w : Word) (n M h : Nat)

structure Alias (s : Nat) : Prop where
  late : 0<s
  inside : ∀m<slots n, dateAt p w n m+s<beginAt p w (n+1)
  phase : ∀m<slots n,Bearing.angle (pointAt p w n m+↑s) (dateAt p w n m+s)=92
  same : ∀m<slots n,view M h (bed p w) (Bearing.ray p w n) (dateAt p w n m+s)=
    view M h (bed p w) (Bearing.ray p w n) (dateAt p w n m)
  opposite : ∀m<slots n,run (bed p w) (dateAt p w n m+s) (pointAt p w n m+↑s)=true ↔
    (flow p w n).head?≠some true

theorem long (m : Nat) : n<dateAt p w n m := by
  have g : n<slots n := Nat.lt_of_le_of_lt (show n≤3*n by omega) Nat.lt_two_pow_self
  have e := Quadrant.positive p w n (Quadrant.pick p w n m)
  have a : slots n≤Quadrant.interval p w n (Quadrant.pick p w n m) := by
    rw [Quadrant.formula]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have v := Nat.le_mul_of_pos_left (Quadrant.interval p w n (Quadrant.pick p w n m))
    (meter p w).positive
  rw [Quadrant.beat,Quadrant.atTime,Quadrant.delay]
  omega

theorem beyond (live : flow p w n≠[]) (pos : 0<M) (z : M≤n) (b : h≤n) :
    ∃s,Alias p w n M h s := by
  obtain ⟨a,d,e,g,l,r⟩ := splitMod M pos
  subst M
  have t : n<slots n := Nat.lt_of_le_of_lt (show n≤3*n by omega) Nat.lt_two_pow_self
  exact ⟨offset p w n d,delay p w n d g,
    fun m f => inside p w n d live m f (by omega),fun m _ => angularCopy p w n d m,
    fun m _ => matching p w n d a g (by omega) h _ (Nat.lt_of_le_of_lt b (long p w n m)),
    fun m _ => bit p w n d g live m⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aftertone
