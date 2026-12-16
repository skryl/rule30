import Rule30.HiddenTileHollyApexBankRun

/-! A different, autonomous control for exactly the same register.
The departing head is XORed with NAND of the two rear cells. The
other three bits move one slot closer to the head. One command
runs at the same rate on all sixteen inputs. -/
namespace Rule30.TagRelay.Apex.Bank.Gate
open HiddenTile.Holly.Home.Sixteen (Nibble Ready place placed)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def script : Rule30.TagRelay.Sixteen.Switch.Program :=
  [.key false,.spin 4,.key false,.spin 15,.key false,.spin 11,.wide true,.spin 4,
   .key false,.spin 8,.key false,.wide false,.spin 15,.wide true,.spin 10]
def period := 40708
def issue := Bridge.drive script
def nand (p q : Bool) := !(p && q)
def answer (v : Nibble) := xor (a v) (nand (c v) (d v))
def step (v : Nibble) := push v (answer v)
def state (v : Nibble) : Nat → Nibble
  | 0 => v
  | k+1 => step (state v k)

def program : Stream.Program := fun _ => Bridge.command script
def control := Stream.tape program 0
def Loaded (x : Row) (v : Nibble) := Ready x control (phase v)
variable {x y : Row} {v : Nibble}

theorem duration : Bridge.date script=period := rfl
theorem action (v : Nibble) : Bridge.station script (phase v)=phase (step v) := by
  decide +revert +kernel

theorem reversible (v w : Nibble) : step v=step w ↔ v=w := by decide +revert +kernel
theorem components (v : Nibble) :
    a (step v)=b v ∧ b (step v)=c v ∧ c (step v)=d v ∧ d (step v)=answer v :=
  independent _ _ _ _

theorem repeats : Echo.Repeats program 1 := fun _ => rfl

theorem ready (g : Loaded x v) : Ready x (issue control) (phase v) := by
  have z := Stream.installed program 0
  rw [Nat.zero_add,repeats.tape] at z
  exact ⟨g.base.trans z,g.word⟩

theorem initial (v : Nibble) : Loaded (place control (phase v)) v := placed _ _

theorem installed : ∃e : Encoding,∀v : Nibble,Loaded (e.row (queue v)) v := by
  obtain ⟨e,z⟩ := repeats.encoding (by decide) choose
  refine ⟨e,fun i => ?_⟩
  have h : ∀v : Nibble,choose (queue v)=phase v := by decide +kernel
  have r := z (queue i)
  rwa [h] at r

theorem advance (g : Ready x (issue y) (phase v)) :
    Ready (run x period) y (phase (step v)) := by
  have z := Bridge.send script g
  rwa [duration,action] at z

theorem visit (g : Loaded x v) (k : Nat) :
    Loaded (run x (period*k)) (state v k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add,state]
    exact advance (ready ih)

theorem measured (g : Loaded x v) (k : Nat) :
    Cells (run x (period*k+663)) (state v k) := by
  rw [run_add]
  exact raw script (ready (visit g k))

def row (x : Row) (k : Nat) := run x (period*k+663)

theorem feedback (g : Loaded x v) (k : Nat) :
    let z := row x k
    let w := row x (k+1)
    w (-518)=z (-458) ∧ w (-458)=z (-361) ∧ w (-361)=z (-365) ∧
      w (-365)=xor (z (-518)) (nand (z (-361)) (z (-365))) := by
  have u := measured g k
  have f := measured g (k+1)
  rw [state] at f
  have h := components (state v k)
  dsimp only [row]
  rw [f.1,f.2.1,f.2.2.1,f.2.2.2.1,h.1,h.2.1,h.2.2.1,h.2.2.2,u.1,u.2.1,u.2.2.1,
    u.2.2.2.1]
  simp [answer]

end Rule30.TagRelay.Apex.Bank.Gate
