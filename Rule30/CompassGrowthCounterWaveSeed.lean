import Rule30.CompassGrowthCounterWaveGuard

/-!
A direct encoder that never evaluates the final test or its write.
The lower part is computed from a constant wall using just a delay
and the two input control bits. The upper part is the original
one-pulse launch. Number guard cells by distance below the auxiliary.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
open Queue.Flare (bit)
open Ruler (frame origin)

def pad (n : Nat) :=
  if 7<n then bit (25-↑n) else (48:Nat).testBit (7-n)

/-- Recover the lower cells, never querying the future row at distance 0. -/
def back (b c : Bool) (u : Nat → Bool) : Nat → Bool
  | 0 => b
  | 1 => u 1 ^^ (b || c)
  | n+2 => u (n+2) ^^ (back b c u (n+1) || back b c u n)

def guard (b c : Bool) : Nat → Nat → Bool
  | 0 => pad
  | t+1 => back b (c && decide (t=0)) (guard b c t)

theorem previous {z : Row} {a : Int} {u : Nat → Bool} {b c : Bool}
    (h : z a=b) (g : z (a+1)=c)
    (v : ∀ n : Nat, 0<n → u n=frame z 1 (a-↑n)) (n : Nat) :
    back b c u n=z (a-↑n) := by
  have f (i : Int) : frame z 1 i=(z i ^^ (z (i+1) || z (i+2))) := by
    rw [show 1=0+1 from rfl,Pulse.update,origin]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [back,h]
    | 1 =>
      rw [back,v 1 (by decide),f,show a-↑(1:Nat)+1=a by omega,
        show a-↑(1:Nat)+2=a+1 by omega,h,g]
      simp
    | k+2 =>
      rw [back,v _ (by omega),f,ih (k+1) (by omega),ih k (by omega),
        show a-↑(k+2:Nat)+1=a-↑(k+1:Nat) by omega,
        show a-↑(k+2:Nat)+2=a-↑k by omega]
      simp

theorem same_guard (c : Bool) (n : Nat) : guard true c n=guard true false n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [guard,guard,ih]
    funext i
    induction i using Nat.strongRecOn with
    | ind i prev =>
      match i with
      | 0 => rfl
      | 1 => simp [back]
      | k+2 =>
        rw [back,back,prev (k+1) (by omega),prev k (by omega)]

variable (x y : Nat)

theorem step_view (t : Nat) (i : Int) :
    frame (onRay x y t) 1 i=onRay x y (t+1) i := by
  rw [onRay,view,frame,PhaseReader.shift,onRay,view,PhaseReader.atSite,run_add]
  congr 1
  omega

theorem ready (n : Nat) (h : 0<n) :
    pad n=onRay x y (delay x y) ((layout (x+y)).aux 0-↑n) := by
  have a : left (station x y)+7=target x y := rfl
  rw [onRay,view,PhaseReader.atSite,(restored x y).1,
    show offset x y+↑(delay x y)+((layout (x+y)).aux 0-↑n)=target x y-↑n by
      unfold offset edge;omega,destination]
  unfold pad
  split
  · rw [if_pos (by omega),show 18+(target x y-↑n-left (station x y))=25-↑n by omega]
  rw [if_neg (by omega),if_pos (by unfold target;omega)]
  congr 1
  omega

theorem lower {t k : Nat} (e : t+k=delay x y) :
    let q := layout (x+y)
    ∀ n : Nat, 0<n → guard (odd y) (tilt q) k n=onRay x y t (q.aux 0-↑n) := by
  dsimp only
  induction k generalizing t with
  | zero => rw [show t=delay x y by omega];exact ready x y
  | succ k ih =>
    obtain ⟨a,g⟩ := controls x y (t:=t) (by omega)
    rw [show (decide (t+1=delay x y))=decide (k=0) from decide_eq_decide.mpr (by omega)] at g
    rw [guard]
    intro n _
    apply previous a g _ n
    intro d hd
    rw [step_view]
    exact ih (t:=t+1) (by omega) d hd

def stitch : Row := fun i =>
  let q := layout (x+y)
  let r := offset x y+q.aux 0
  if i<r then guard (odd y) (tilt q) (delay x y) (r-i).toNat
  else later q y (beginAt q x) (i-offset x y)

theorem stitched : stitch x y=seed x y := by
  let q := layout (x+y)
  let r := offset x y+q.aux 0
  funext i
  rw [stitch]
  split
  · rename_i h
    have u : 0<(r-i).toNat := by change i<r at h;omega
    have a := lower x y (t:=0) (k:=delay x y) (by omega) _ u
    change guard (odd y) (tilt q) (delay x y) (r-i).toNat=_
    rw [a,onRay,view,PhaseReader.atSite,run,
      show offset x y+↑(0:Nat)+((layout (x+y)).aux 0-↑(r-i).toNat)=i by
        unfold r q at *;omega]
  have a := installed_rays x y (i-offset x y) (by omega)
  rw [PhaseReader.atSite,show offset x y+(i-offset x y)=i by omega] at a
  exact a.symm

def direct := assemble stitch offset

theorem identical : direct=code := by
  have e : stitch=seed := by funext x y;exact stitched x y
  rw [direct,e,code]

theorem direct_correct :
    Halts (Two.step program) (Two.stopped program) (initial x y) ↔
      detector.eventually (direct.row (Growth.input x y)) := by
  rw [identical]
  exact correct x y

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
