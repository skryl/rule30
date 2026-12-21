import Rule30.BobbinLogicReturnCyclerRelayValues

/-! Three independent live operands per lane. The computed choice
routes the middle operand to either accumulator. The next three
ordinary sweeps do the same addition again, for all subsequent time. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Router
open HiddenTile.Ivy.Fifo (line)
open Action (rep)
open Reel (ticks)
open Drift (Sends)
open Rates (mark frame constant extend bump)
set_option Elab.async false
set_option maxRecDepth 13000

structure Lane where
  x : Nat
  y : Nat
  z : Nat
  west : Bool → Bool

def first (b : Bool) (a : Lane) := if a.west b then a.y else 0
def second (b : Bool) (a : Lane) := if a.west b then 0 else a.y
def fence (b : Bool) : Tape := if b then [2] else []

def wire : List Lane → ArrayCode
  | [] => .last (fun _ => ⟨1,Drift.convert [1] [4] [2]⟩)
  | a::v =>
    .more (fun _ => Drift.convert [1] [1] [2]) a.x <|
    .more (fun b => Drift.convert [1] [0] (fence (!a.west b))) a.y <|
    .more (fun b => Drift.convert [0] [1] (fence (a.west b))) a.z (wire v)

def seed (k n : Nat) (v : List Lane) := tape k n (wire v)
def gap (j r : Nat) := rep (mark j 0) r

def lanes (j : Nat) (b : Bool) : List Lane → Tape
  | [] => []
  | a::v => ticks 1 a.x ++ (Rates.block j (first b a) ++ (gap j (second b a) ++
       (ticks 1 a.z ++ (mark j 2 ++ lanes j b v))))

def bank (j : Nat) (b : Bool) (v : List Lane) := mark j 2 ++ lanes j b v

theorem once (k : Nat) (sel : Bool → Bool) (v : List Lane) :
    ∃u g e r : Tape, ∀x y z,
      prepare k true (wire (⟨x,y,z,sel⟩::v)) =
        u++(ticks 0 x++(g++(ticks 0 y++(e++(ticks 0 z++r))))) := by
  let a := fun _ : Bool => Drift.convert [1] [1] [2]
  let f := fun b => Drift.convert [1] [0] (fence (!sel b))
  let d := fun b => Drift.convert [0] [1] (fence (sel b))
  let m := Choice.quiet k
  let t := Drift.convert m m right
  refine ⟨Drift.convert (reply k) m (Choice.gap true a++left),
    t++Drift.convert m m (Choice.gap false f++left),
    t++Drift.convert m m (Choice.gap false d++left),
    t++prepare k false (wire v),?_⟩
  intro x y z
  rw [wire,prepare,prepare,prepare]
  simp only [List.append_assoc]
  rfl

theorem split (b : Bool) (a : Lane) (w : Tape) :
    fence (!a.west b)++(ticks 0 a.y++(fence (a.west b)++w)) =
    Rates.block 0 (first b a)++(gap 0 (second b a)++w) := by
  unfold first second
  cases a.west b <;> simp only [fence,Bool.not_false,Bool.not_true,if_true,if_false,
    Bool.false_eq_true,Rates.block,gap,List.append_assoc] <;> rfl

theorem armed (b : Bool) (v : List Lane) :
    (target b (wire v)).write=1 ∧ Sends [1] (target b (wire v)).ones [4] (bank 0 b v) := by
  induction v with
  | nil =>
    have h := Drift.realizes [1] [4] [2] rfl
    simpa only [wire,target,bank,lanes,List.append_nil] using
      (show (1:Digit)=1 ∧ Sends [1] (Drift.convert [1] [4] [2]) [4] (mark 0 2)
       from ⟨rfl,h⟩)
  | cons a v ih =>
    have h := Reel.copies (show Sends [1] [0] [1] [1] from ⟨rfl,rfl⟩)
    have z := Reel.copies (show Sends [0] [0] [0] [0] from ⟨rfl,rfl⟩) a.y
    have f := (Drift.realizes [0] [1] (fence (a.west b)) rfl).join ((h a.z).join ih.2)
    have g := (Drift.realizes [1] [0] (fence (!a.west b)) rfl).join (z.join f)
    rw [split] at g
    have j := (Drift.realizes [1] [1] [2] rfl).join ((h a.x).join g)
    rw [wire,target,target,target,pre,pre,pre]
    exact ⟨ih.1,by simpa only [List.append_assoc,bank,lanes] using j⟩

theorem ready (b : Bool) (v : List Lane) :
    turn (target b (wire v))=⟨4,bank 0 b v⟩ := by
  obtain ⟨e,h⟩ := armed b v
  have s := Scale.closes (p:=1) (q:=4) (i:=[1]) (a:=(target b (wire v)).ones)
    (by rw [h.1];rfl)
  rw [turn,e]
  exact s.trans (by rw [h.2])

theorem feed (r j : Nat) : Sends frame (gap j r) frame (gap (j+1) r) :=
  Scale.copies (extend 0 (.inl rfl) j) r

theorem step (b : Bool) (j : Nat) (v : List Lane) :
    Sends frame (lanes j b v) frame (lanes (j+1) b v) := by
  induction v with
  | nil => exact Sends.empty _
  | cons a v ih =>
    exact (constant _).join ((bump _ _).join ((feed _ _).join
      ((constant _).join ((extend 2 (.inr rfl) _).join ih))))

theorem advance (b : Bool) (v : List Lane) (j : Nat) :
    turns ⟨4,bank 0 b v⟩ (3*j)=⟨4,bank j b v⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,turns.add,ih]
    have h := (extend 2 (.inr rfl) j).join (step b j v)
    have g := Scale.closes (p:=4) (q:=4) (i:=frame) (a:=bank j b v)
      (by rw [bank,h.1];rfl)
    rw [bank,h.2] at g
    exact g

theorem orbit {k n : Nat} {b : Bool} (h : Hits k n b) (v : List Lane) (j : Nat) :
    let w := seed k n v
    Fifo.read w (stamp w (6*k+42+3*j))=⟨4,bank j b v⟩ := by
  dsimp only
  rw [Fifo.exact,seed,tape,Energy.install,turns.add,show 6*k+42=time k+1 from rfl,
    turns,selected h,ready,advance]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Router
