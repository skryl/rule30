import Rule30.TagRelayHeadFeedback
import Rule30.TagRelayScopeDetector

/-! Use the same commands for an infinite western program. The
initial register is independent of the program. For every old input
the entire family shares one pair of periodic exterior words. -/
namespace Rule30.TagRelay.Head.Stream
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Radix (Control)
open HiddenTile.Holly.Home.Radix.Station (Program maps deck circuit Repeats)
open Ivy.Fifo (Word)

theorem path (p : Path) (h : Radix.Path 18 p.src p.dst p.gate) :
    Radix.Path 792 Radix.entering (Radix.leaving p.next) p.stage :=
  ((Radix.Path.code p.lead p.leadCost p.route).join h).join
    (Radix.Path.code p.back p.backCost p.leave)

def old (d : Bool) : Control where
  stage := (Old.path d).stage
  next := id
  checked := by
    apply path (Old.path d)
    constructor
    · intro x y j l h
      change Old.gate d x j=Old.gate d y j
      apply batchSame _ Toggle.guards.1 l
      intro z u v
      change j+19*↑(10:Nat)≤z at u
      apply batchSame _ (Old.safe d) v
      intro r a b
      change z+19*↑(8:Nat)≤r at a
      exact h r (by omega) b
    · exact fun a => Old.cross a
    intro x y z i r j t u v l e
    exact sameWest u.base v.base (by omega)

def readMap (m : Mode) : Control where
  stage := (active m).path.stage
  next := advance m
  checked := by
    apply path (active m).path
    constructor
    · exact (Radix.Path.pin id Hub.first).west
    · exact fun a => Head.cross a
    intro x y z i r j t u v l e
    exact sameWest u.base v.base (by omega)

def rotate : Control where
  stage := Toggle.stage Hub.first
  next := Toggle.next Hub.first
  checked := by
    have a : Radix.Path 585 Radix.entering (Radix.exposed id Hub.first)
        (load (Toggle.beforeGate Hub.first)) :=
      Radix.Path.code _ (Toggle.beforeCost _) (Toggle.beforeAction _)
    exact (a.join (Radix.Path.pin id Hub.first)).join (Radix.Three.exitPath _)

def control (ds : Word) : Program := fun k =>
  if k<3 then rotate else if k<startOf ds then old (digit ds k)
  else readMap (mode (k-startOf ds))

def Loaded (x : Row) (a b c : Bool) (ds : Word) :=
  Radix.Station.Ready x (control ds) 0 (triple a b c)

variable {x y : Row} {i : Value} {k n : Nat} {a b c : Bool} {ds : Word}

theorem payload (ds : Word) (k : Nat) (y : Row) :
    circuit (control ds k) y=(script ds k).load y := by
  rw [control,script]
  split
  · rfl
  split <;> rfl

theorem same (ds : Word) (k : Nat) : (control ds k).next=(script ds k).step := by
  rw [control,script]
  split
  · rfl
  split <;> rfl

theorem atTurn (g : Radix.Station.Ready x (control ds) 0 i) (k : Nat) :
    Radix.Station.Ready (Home.orbit x k) (control ds) k (mem ds i k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Home.orbit,Nat.mul_succ,run_add,mem.step,←same]
    exact ih.advance

theorem equiv (ds : Word) (i : Value) (k : Nat) :
    state (maps (control ds)) 0 i k=mem ds i k := by
  induction k with
  | zero => rfl
  | succ k h => rw [state,Nat.zero_add,maps,same,h,mem.step]

theorem get (g : Radix.Station.Ready x (control ds) k i) :
    Stock.Round x i (script ds k) (deck (control ds) (k+1)) := by
  rw [Stock.Round,←payload]
  exact g.round

theorem Loaded.pin (g : Loaded x a b c ds) (h : older ds) (k : Nat) :
    Stock.pin x k=showHead (source a b c ds k) := by
  rw [Stock.pin,run_add,←actual _ _ _ h]
  exact present (get (atTurn g k))

theorem Loaded.issued (g : Loaded x a b c ds) (h : older ds) (k : Nat) :
    source a b c ds (k+1)=Permit.issue (Ivy.Fifo.table program k) (source a b c ds k) (Stock.pin x k) := by
  rw [source.step,g.pin h k]
  cases source a b c ds k with
  | nil => rfl
  | cons d w => cases d <;> rfl

theorem suffix (ds : Word) (k : Nat) :
    control ds (startOf ds+k)=readMap (mode k) := by
  rw [control,if_neg (by unfold startOf;omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem cyclic (ds : Word) : Repeats (control ds) (startOf ds+8) 6 := by
  refine ⟨by decide,fun k l => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show startOf ds≤k by omega)
  rw [Nat.add_assoc,suffix,suffix,mode,dif_neg (by omega),mode,dif_neg (by omega),
    Nat.add_mod_right]

theorem station (ds : Word) :
    ∃e : Encoding,∀a b c : Bool,Loaded (e.row [a,b,c]) a b c ds := by
  obtain ⟨e,g⟩ := Radix.Station.periodic (cyclic ds)
  exact ⟨e,fun a b c => g [a,b,c]⟩

end Rule30.TagRelay.Head.Stream
