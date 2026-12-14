import Rule30.CompassProbeContact

/-!
Both literal observations in the delayed XOR recur on the same
orbit. A separate one-site diagnostic isolates the role of the
written cell after the first operation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler
open Arithmetic (Agree iterate)

variable {x : Row} {n d s m e v u : Nat}

theorem launch.plus (x : Row) (m k : Nat) :
    launch x (m+k)=launch (launch x m) k := by
  rw [launch,launch,launch,Nat.mul_add,add]

theorem revisit (h : Ready x) (m w k : Nat) :
    Above (launch x (m+2^w*k)) (launch x m) w := by
  have a := launch.ready h m
  rw [launch.plus,← a.whole,launch]
  rw [orbit]
  exact put.agree ((view.law 32).repeats w k _)

theorem observe (h : Ready x) (m w k d t : Nat) (lo : d<w) :
    raw x (m+2^w*k) d t=raw x m d t := by
  rw [raw.view,raw.view]
  exact (revisit h m w k).later t _ (by unfold loc;omega)

theorem peek.raw (x : Row) (m d : Nat) : peek x m d=Probe.raw x m d (wait d) := by
  rw [peek.window,Probe.window,Probe.raw.view]

theorem contactAgain (h : Ready x) (m w k d : Nat) (lo : d<w) :
    Contact x (m+2^w*k) d ↔ Contact x m d := by
  have a (i : Nat) (hi : i≤d) : peek x (m+2^w*k) i=peek x m i := by
    rw [peek.raw,peek.raw,observe h _ _ _ _ _ (by omega)]
  constructor <;> intro p
  · exact ⟨fun i l => (a i (by omega)).symm.trans (p.1 _ l),(a d (by omega)).symm.trans p.2⟩
  exact ⟨fun i l => (a i (by omega)).trans (p.1 _ l),(a d (by omega)).trans p.2⟩

/-- One pair of initial bits works for every later read below. -/
theorem Transfer.forever (h : Transfer n d s m e v u) (w old : Bool) :
    ∃ b c : Bool, let x := code.row (Probe.program s u b c)
      Pass x n d s ∧ written x n d s=w ∧
      ∀ k : Nat, let q := m+2^(u+1)*k
        (Contact x q s ↔ w≠written seed n d s) ∧
        raw x q u (wait s)=old ∧ written x q s u=(old ^^ (w ^^ written seed n d s)) := by
  obtain ⟨b,c,a,p,g,f,t⟩ := h.program w old
  have r : Ready (code.row (Probe.program s u b c)) := by rw [encoded];exact put.ready _
  refine ⟨b,c,a,p,?_⟩
  intro k
  dsimp only
  have l := h.location
  rw [contactAgain r _ _ _ _ (by omega)]
  unfold written
  rw [observe r _ _ _ _ _ (by omega),
    observe r _ _ _ _ _ (by omega)]
  exact ⟨f,g,t⟩

def edit (x : Row) (n d s m : Nat) :=
  let t := 32*n+wait d+5
  frame (Switch.flip (frame x t) (loc s)) (32*m-t)

theorem edit.edge (x : Row) (n d s m : Nat) (h : 32*n+wait d+5≤32*m) :
    Rightmost (edit x n d s m) (launch x m) (loc s) := by
  let t := 32*n+wait d+5
  have a := front (switched (frame x t) s) (32*m-t)
  rw [← add,Nat.add_sub_of_le h] at a
  exact a

/-- Here only, complement the first write immediately after it is
made. Even with every other cell fixed, this changes the later
contact and a physical toggle. Its location can depend on the
history of the suffix. -/
theorem Transfer.diagnostic (h : Transfer n d s m e v u) :
    let y := edit seed n d s m
    ∃ r, Pass y 0 s r ∧ r<v ∧
      written seed m s r=raw seed m r (wait s) ∧
      written y 0 s r=(!raw y 0 r (wait s)) := by
  let y := edit seed n d s m
  have a := h.second.contact.sound (fun _ _ => rfl)
  have b := h.separate
  have q := shifted (edit.edge seed n d s m (Nat.le_of_lt h.later)) a (by omega)
  have g : Lead (launch y 0) s := by rw [launch,Nat.mul_zero,origin];exact q
  have f := g.pass
  have l := f.near
  have t := h.second.near
  exact ⟨_,f,by omega,a.hold (by omega) (by omega) (fun _ _ => rfl),f.toggle⟩

end Rule30.Rotor.Front.Pair.Compass.Probe
