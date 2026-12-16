import Rule30.ForwardLoomSpindleJoin

/-! Two independent raw sites load the FIFO. After an arbitrary
number of real record regenerations the existing two slots enter
the NAND run. There is no intermediate decoding or second setup. -/
namespace Rule30.ForwardLoom.Spindle.Buffer
open HiddenTile.Holly.Home.Nine (found detector)
open HiddenTile.Ivy.Fifo (line)
open HiddenTile.Birch (Exterior)
open Bobbin (source stride)

def row (d r : Nat) (a b : Bool) :=
  Pins.board (Chain.control (pace d false) (turns d r)) (Nand.pending a b)
def state (r : Nat) (a b : Bool) := rotate false (Nand.pending a b) r
def time (d r : Nat) := Chain.time (turns d r)
def sample (x : Row) (k : Nat) := read (run x (Pins.delay+stride*k))

theorem ready (d r : Nat) (a b : Bool) :
    Pins.Ready (row d r a b) (Chain.control (pace d false) (turns d r)) (Nand.pending a b) :=
  Pins.ready _ _

theorem raw (d r : Nat) (a b : Bool) :
    row d r a b 36=a ∧ row d r a b 30=b ∧ row d r a b 31=true :=
  (ready d r a b).raw

theorem independent (d r : Nat) (a b c e : Bool) (j : Int) (h : j≠36) (l : j≠30) :
    row d r a b j=row d r c e j := by
  by_cases u : j=31
  · rw [u,(raw d r a b).2.2,(raw d r c e).2.2]
  exact Pins.independent _ _ _ _ h l u

theorem periodic (d r : Nat) :
    ∃m n,0<n ∧ ∀a b,Exterior (row d r a b) m n := by
  obtain ⟨m,n,l,u⟩ := (ready d r false false).periodic (Chain.repeats _ _)
  refine ⟨m,n,l,fun a b k => ?_⟩
  rw [independent d r a b false false _ (by omega) (by omega),u k,
      independent d r a b false false _ (by omega) (by omega)]

theorem quiet (d r : Nat) : Chain.Quiet (pace d false) (turns d r) := by
  intro j _
  unfold pace
  split <;> decide

theorem accumulated (d r : Nat) (a b : Bool) :
    eval (pace d false) (Nand.pending a b) (turns d r)=
      Nand.pending (state r a b).a (state r a b).b := by
  rw [lap]
  have h : ∀j,(state j a b).c=true := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  change state r a b=Nand.pending (state r a b).a (state r a b).b
  rw [Nand.pending,←h r]

theorem stored (d r : Nat) (a b : Bool) {k : Nat} (h : k≤turns d r) :
    line source (queue d false 0 (Nand.pending a b)) (5*k)=
      queue d false (k%(d+1)) (sample (row d r a b) k) := by
  rw [sample,run_add,(Chain.begin (ready _ _ _ _)).before h,exact]

theorem consumed (d r : Nat) (a b : Bool) :
    Nand.Loaded (run (row d r a b) (time d r)) (state r a b).a (state r a b).b :=
  Chain.enter (ready d r a b) (accumulated _ _ _ _)

theorem alarm (d r : Nat) (a b : Bool) (t : Nat) :
    let u := state r a b
    let hit := Chain.ring (turns d r) u.a u.b t
    (found (row d r a b) t ↔ hit) ∧ (detector.fires (run (row d r a b) t) ↔ hit) :=
  Chain.alarm (ready _ _ _ _) (quiet d r) (accumulated _ _ _ _) t

theorem first (d r : Nat) (a b : Bool)
    (u : (!((state r a b).a && (state r a b).b))=true) :
    Retry.First (row d r a b) (time d r+Nand.stamp (state r a b).a (state r a b).b) :=
  Chain.first (ready _ _ _ _) (quiet d r) (accumulated _ _ _ _) u

theorem silent (d r : Nat) (a b : Bool)
    (h : (state r a b).a=true) (l : (state r a b).b=true) (t : Nat) :
    ¬found (row d r a b) t ∧ ¬detector.fires (run (row d r a b) t) :=
  Chain.never (ready _ _ _ _) (quiet d r) (by rw [accumulated,h,l]) t

theorem nand (a b : Bool) (k : Nat) :
    detector.fires (run (row 0 0 a b) (Pins.delay+(stride*k+952))) ↔
      (!(a && b))=true ∧ Nand.due a b≤k := by
  rw [run_add]
  exact (consumed 0 0 a b).nand k

end Rule30.ForwardLoom.Spindle.Buffer
