import Rule30.PentaTollLiteral

/-! Fifty-nine gates per turn, repeated without limit. The
class of gates and their physical coordinates are independent
of the data. -/
namespace Rule30.Penta.Toll.Binary
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

abbrev Batch := {w : List Op // w.length=59}
abbrev Feed := Nat → Batch

def cast (w : Batch) : {d : Five.Device // d.cost=779} :=
  ⟨make w.val,by rw [cost,w.property]⟩

def prog (u : Feed) := devices (fun i => cast (u i))
def block (u : Feed) (i : Nat) := (u i).val
def reg (u : Feed) (d : Bool) : Nat → Bool
  | 0 => d
  | i+1 => (block u i).foldl value (reg u d i)
def signal (u : Feed) (d : Bool) (i : Nat) := state (reg u d i)
def board (u : Feed) (d : Bool) := row (prog u) (state d)
def last (u : Feed) (i : Nat) :=
  skew (skew (skew (gate (flight (supply (prog u) (i+1))))))

variable {u : Feed} {d : Bool} {i k : Nat}

theorem runs (u : Feed) (d : Bool) : Runs (prog u) 0 (signal u d) := by
  intro i
  rw [Nat.zero_add,signal,signal,reg,←process]
  exact deviceCarries (cast (u i)).val (cast (u i)).property _

theorem begins (u : Feed) (d : Bool) : Ready (board u d) (prog u) 0 (signal u d 0) :=
  seed _ _

theorem slot (u : Feed) (d : Bool) (i : Nat) :
    At (block u i) (run (board u d) (period*i)) (last u i) (reg u d i) := by
  have h := ((begins u d).after (runs u d) i).installed
  rw [Nat.zero_add] at h
  exact h

theorem reports (u : Feed) (d : Bool) (t : Nat) :
    let x := board u d
    (plate.fires (run x t) ↔ ∃k,t=anchor k ∧ reg u d (k+1)=true) ∧
    (sparse (run x) t ↔ plate.fires (run x t)) ∧
    (heard x t ↔ plate.fires (run x t)) := by
  have a := begins u d
  have g := runs u d
  have b := a.spatial g t
  refine ⟨?_,((a.screen g).taps t).trans b.symm,(a.vertical g t).trans b.symm⟩
  rw [b]
  simp only [signal,marked]

theorem encoding (u : Feed) (n r : Nat) (l : 0<r) (h : ∀k,n≤k → u (k+r)=u k)
    (d : Bool) : (code (prog u) n r (state false) (fun w => state (w.headD false))).row [d]
      =board u d := by
  have q : Repeats (prog u) n r := ⟨l,by intro i a;simp only [prog,devices,h i a]⟩
  exact q.built (runs u false) _ [d]

end Rule30.Penta.Toll.Binary
