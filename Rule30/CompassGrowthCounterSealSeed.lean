import Rule30.CompassGrowthCounterSeal

/-!
The lower part consumes a constant pad and two boundary histories
at times 0 through delay-1. It does not request the chosen output
at the terminal tick, or any program labels. The upper part is
copied directly from the original launch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
open Stop.Wave (pad back previous)
open Ruler (frame)
namespace Board
variable (b : Board)

def guard : Nat → Nat → Bool
  | 0 => pad
  | k+1 =>
    let z := frame b.x (b.delay-(k+1))
    back (z (-↑b.depth)) (z (-↑b.depth+1)) (guard k)

theorem step_view (t : Nat) (i : Int) :
    frame (b.onRay t) 1 i=b.onRay (t+1) i := by
  rw [onRay,frame,PhaseReader.shift,onRay,PhaseReader.atSite,run_add]
  congr 1
  omega

theorem ready (n : Nat) (h : 0<n) :
    pad n=b.onRay b.delay (-↑b.depth-↑n) := by
  have a : Stop.left b.station+7=b.target := rfl
  rw [onRay,PhaseReader.atSite,b.restored.1,
    show b.offset+↑b.delay+(-↑b.depth-↑n)=b.target-↑n by unfold offset edge;omega,destination]
  unfold pad
  split
  · rw [if_pos (by omega),show 18+(b.target-↑n-Stop.left b.station)=25-↑n by omega]
  rw [if_neg (by omega),if_pos (by unfold target;omega)]
  congr 1
  omega

theorem below {t k : Nat} (e : t+k=b.delay) :
    ∀ n : Nat, 0<n → b.guard k n=b.onRay t (-↑b.depth-↑n) := by
  induction k generalizing t with
  | zero => rw [show t=b.delay by omega];exact b.ready
  | succ k ih =>
    rw [guard,show b.delay-(k+1)=t by omega]
    intro n _
    apply previous (b.preserved t _ (Int.le_refl _)) (b.preserved t _ (by omega)) _ n
    intro d hd
    rw [step_view]
    exact ih (t:=t+1) (by omega) d hd

def stitch : Row := fun i =>
  let r := b.offset-↑b.depth
  if i<r then b.guard b.delay (r-i).toNat else b.x (i-b.offset)

theorem stitched : b.stitch=b.seed := by
  let r := b.offset-↑b.depth
  funext i
  rw [stitch]
  split
  · rename_i h
    have u : 0<(r-i).toNat := by change i<r at h;omega
    have a := b.below (t:=0) (k:=b.delay) (by omega) _ u
    change b.guard b.delay (r-i).toNat=_
    rw [a,onRay,PhaseReader.atSite,run,
      show b.offset+↑(0:Nat)+(-↑b.depth-↑(r-i).toNat)=i by unfold r at *;omega]
  have a := b.installed (i-b.offset) (by omega)
  rw [PhaseReader.atSite,show b.offset+(i-b.offset)=i by omega] at a
  exact a.symm

end Board

def encode (f : Nat → Nat → Board) :=
  Stop.Wave.assemble (fun x y => (f x y).stitch) (fun x y => (f x y).offset)

theorem encoded (f : Nat → Nat → Board) (x y : Nat) :
    (encode f).row (Growth.input x y)=(f x y).seed := by
  have p : Growth.operands (Growth.input x y)=(x,y) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  funext i
  rw [Encoding.row]
  simp only [encode,Stop.Wave.assemble,p]
  split
  · rename_i h
    rw [Stop.exterior_read,(f x y).lower _ h]
    congr 1
    omega
  dsimp only
  split
  · simp only [p,List.get_eq_getElem,List.getElem_ofFn,Board.stitched]
    rw [show (6:Int)+↑(i-6).toNat=i by omega]
  rename_i h
  simp only [p,List.length_ofFn] at h
  rw [(f x y).restored.2 _ (by omega)]
  simp [Watched.code,Period.read]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
