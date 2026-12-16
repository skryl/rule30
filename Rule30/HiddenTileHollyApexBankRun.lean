import Rule30.HiddenTileHollyApexBank

/-! Every block of five Bobbin pops on the same infinite Rule 30
orbit. The input-dependent patch chooses one of sixteen labels.
One and the same command runs on every return. -/
namespace Rule30.TagRelay.Apex.Bank
open HiddenTile.Holly.Home.Sixteen (Nibble Ready place placed)
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Logic (bit)

def program : Stream.Program := fun _ => Bridge.command script
def control := Stream.tape program 0
def Stores (x : Row) (v : Nibble) := Ready x control (phase v)
def choose (w : Word) := phase (((List.finRange 16).find? fun i => queue i == w).getD 0)

variable {x : Row} {v : Nibble}

theorem repeats : Echo.Repeats program 1 := fun _ => rfl

theorem ready (g : Stores x v) : Ready x (issue control) (phase v) := by
  have z := Stream.installed program 0
  rw [Nat.zero_add,repeats.tape] at z
  exact ⟨g.base.trans z,g.word⟩

theorem initial (v : Nibble) : Stores (place control (phase v)) v := placed _ _

theorem installed : ∃e : Encoding,∀v : Nibble,Stores (e.row (queue v)) v := by
  obtain ⟨e,z⟩ := repeats.encoding (by decide) choose
  refine ⟨e,fun i => ?_⟩
  have h : ∀v : Nibble,choose (queue v)=phase v := by decide +kernel
  have r := z (queue i)
  rwa [h] at r

theorem visit (g : Stores x v) (k : Nat) :
    Stores (run x (period*k)) (turn v k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add,turn]
    exact advance (ready ih)

theorem measured (g : Stores x v) (k : Nat) :
    Cells (run x (period*k+663)) (turn v k) := by
  rw [run_add]
  exact read (ready (visit g k))

def decode (w : Row) := label (w (-518)) (w (-458)) (w (-361)) (w (-365))

theorem decoded (g : Cells x v) : decode x=v := by
  rw [decode,g.1,g.2.1,g.2.2.1,g.2.2.2.1]
  exact (by decide +kernel : ∀u : Nibble,label (a u) (b u) (c u) (d u)=u) _

theorem faithful (g : Stores x v) (k : Nat) :
    line source (queue v) (5*k)=queue (decode (run x (period*k+663))) := by
  rw [decoded (measured g k),sourceRun]

theorem release (g : Stores x v) (k : Nat) :
    let z := run x (period*k+663)
    let w := run x (period*(k+1)+663)
    w (-518)=z (-458) ∧ w (-458)=z (-361) ∧ w (-361)=z (-365) ∧
      w (-365)=z (-532) ∧ z (-532)=(!(z (-518))) := by
  have u := measured g k
  have f := measured g (k+1)
  rw [turn,rotate,push] at f
  have h := independent (b (turn v k)) (c (turn v k)) (d (turn v k)) (!a (turn v k))
  dsimp only
  rw [f.1,f.2.1,f.2.2.1,f.2.2.2.1,h.1,h.2.1,h.2.2.1,h.2.2.2,u.1,u.2.1,u.2.2.1,
    u.2.2.2.1,u.2.2.2.2]
  simp

theorem reread (g : Stores x v) (k : Nat) :
    run x (period*(k+4)+663) (-518)=run x (period*k+663) (-532) := by
  rw [(release g (k+3)).1,(release g (k+2)).2.1,(release g (k+1)).2.2.1,
    (release g k).2.2.2.1]

end Rule30.TagRelay.Apex.Bank
