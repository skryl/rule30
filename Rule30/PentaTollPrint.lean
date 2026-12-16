import Rule30.PentaTollVector

/-! On every pass two physical operands, their complete output
vector, a generated report and an admission on one orbit. -/
namespace Rule30.Penta.Toll.Chart
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Binary (state)
set_option Elab.async false
abbrev Data := Nat → Pair

def prog (z : Nat → Table) (v : Data) : Program := fun i => Wire.place ((z i).front (v i))
def board (z : Nat → Table) (v : Data) := row (prog z v) (state false)
def reg (z : Nat → Table) (v : Data) : Nat → Five.State
  | 0 => state false
  | k+1 => state ((z k).flag (v k))
def prior (z : Nat → Table) (v : Data) (i : Nat) := if i=0 then false else (z (i-1)).flag (v (i-1))

variable {z : Nat → Table} {v : Data} {i k : Nat}

theorem earlier (z : Nat → Table) (v : Data) (i : Nat) : reg z v i=state (prior z v i) := by
  cases i <;> rfl

theorem runs (z : Nat → Table) (v : Data) : Runs (prog z v) 0 (reg z v) := by
  intro k
  rw [Nat.zero_add,reg,earlier]
  exact Wire.carries ((z k).done (v k) _)

theorem starts (z : Nat → Table) (v : Data) : Ready (board z v) (prog z v) 0 (reg z v 0) :=
  seed _ _

theorem physical (z : Nat → Table) (v : Data) (i : Nat) :
    let x := board z v
    let t := period*i
    run x t (-1)=(v i).1 ∧ run x (t+169) (-79)=(v i).2 ∧ run x (t+169) (-75)=(v i).1 ∧
    vector (run x t) 62=written (z i).codes (v i) ∧
    run x (t+10010) (-4613)=(z i).flag (v i) ∧
    run x (Wire.date i) Wire.site=(z i).flag (v i) ∧ run x (t+10075) (-4642)=(z i).flag (v i) := by
  have g := ((starts z v).after (runs z v) i).installed
  rw [Nat.zero_add,earlier] at g
  let y := gate (flight (supply (prog z v) (i+1)))
  have h : (issue (v i) (z i).codes (onWire (z i).flag)).Live (run (board z v) (period*i))
      (Wire.splice y) (state (prior z v i)) := g
  have a := pins h.split.1
  have b := prints h
  rw [(z i).size] at b
  have q := Wire.trigger (y:=y) g ((z i).done (v i) (prior z v i))
  simp only [←run_add] at a q
  exact ⟨a.1,a.2.1,a.2.2,b,q⟩

theorem reports (z : Nat → Table) (v : Data) (t : Nat) :
    plate.fires (run (board z v) t) ↔ ∃k,t=anchor k ∧ (z k).flag (v k)=true := by
  rw [(starts z v).spatial (runs z v)]
  simp only [reg,Binary.marked]

theorem taps (z : Nat → Table) (v : Data) (t : Nat) :
    sparse (run (board z v)) t ↔ plate.fires (run (board z v) t) :=
  (((starts z v).screen (runs z v)).taps t).trans ((starts z v).spatial (runs z v) t).symm

theorem built (z : Nat → Table) (v : Data) (n r : Nat) (l : 0<r)
    (g : ∀k,n≤k → z (k+r)=z k) (e : ∀k,n≤k → v (k+r)=v k) :
    (Toll.code (prog z v) n r (state false) (fun _ => state false)).row []=board z v := by
  have q : Repeats (prog z v) n r := ⟨l,by intro i a;rw [prog,prog,e i a,g i a]⟩
  exact q.built (runs z v) _ []

end Rule30.Penta.Toll.Chart
