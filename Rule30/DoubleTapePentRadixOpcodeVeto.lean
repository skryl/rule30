import Rule30.DoubleTapePentRadixOpcodeSix

/-! Cancel one productive instruction at either end of the live
handoff. A changed output forces the low opcode on the next scan.
A direct change of that opcode causes the same later reports. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Opcode.Six
open Seven.Six (rules rule Reports)
open Queue (tape)
open Queue.Six (program)

def writeVeto (x : Row) (b : Nat) :=
  Seven.splice x (send (orbit x (Seven.Six.base b+1)) false) (Seven.Six.base b+1) 65778

def readVeto (x : Row) (b : Nat) :=
  Seven.splice x (changed (orbit x (Seven.Six.base b+2)) false) (Seven.Six.base b+2) 60489

variable {x : Row}

theorem issued (g : Live x) (b : Nat) :
    let k := Seven.Six.base b+2
    let t := period*k+60489
    let y := writeVeto x b t
    Command (run x t) true ∧ Command y false ∧
    Routing.Op.LeftEq (Fir.view y 4176) (west rules k false) := by
  dsimp only
  have h := (next g b).fresh false
  dsimp only at h
  constructor
  · rw [run_add]
    exact (productive g b).round.command
  rw [writeVeto,Seven.splice]
  have e : period*(Seven.Six.base b+2)+60489=
      period*(Seven.Six.base b+1)+65778+(3759+60489) := by unfold period;omega
  rw [e,if_neg (by omega),Nat.add_sub_cancel_left]
  exact ⟨h.2,h.1⟩

theorem matched (g : Live x) (b t : Nat) :
    let k := Seven.Six.base b+3
    let y := writeVeto x b (period*k+t)
    let z := readVeto x b (period*k+t)
    y sensor=z sensor ∧ (detector.fires y ↔ detector.fires z) := by
  have h := (next g b).matched (by rw [rule];rfl) false t
  dsimp only at h ⊢
  have e : run (orbit x (Seven.Six.base b+1)) period=orbit x (Seven.Six.base b+2) := by
    rw [orbit,orbit,←run_add,←Nat.mul_succ]
  rw [e] at h
  have l : period*(Seven.Six.base b+3)+t=
      period*(Seven.Six.base b+1)+65778+(3759+period+t) := by unfold period;omega
  have r : period*(Seven.Six.base b+3)+t=
      period*(Seven.Six.base b+2)+60489+(9048+t) := by unfold period;omega
  rw [writeVeto,readVeto,Seven.splice,Seven.splice,if_neg (by omega),if_neg (by omega),
    show period*(Seven.Six.base b+3)+t-(period*(Seven.Six.base b+1)+65778)=3759+period+t by omega,
    show period*(Seven.Six.base b+3)+t-(period*(Seven.Six.base b+2)+60489)=9048+t by omega,
    run_add _ (3759+period),run_add _ 9048]
  exact h

private theorem common : Station.maps (stream rules) = Seven.Six.tracks := by
  have u : Station.maps (stream rules) = fun n => Seven.update (rules n) := rfl
  have v : (fun n => Seven.update (rules n)) = Seven.Six.tracks := rfl
  exact u.trans v

private theorem schedule {z : Row} {k a d m : Nat} {j : Value}
    (g : Station.Restart x z k a d (stream rules) 2 j)
    (s : ∀r,state Seven.Six.tracks (k+1) j r=4 ↔ m≤r) :
    Reports (Seven.splice x z k a) (k+1+m) := by
  intro t
  have e : (∃r,t=anchor (k+1+r) ∧ state Seven.Six.tracks (k+1) j r=4) ↔
      ∃r,k+1+m≤r ∧ t=anchor r := by
    constructor
    · rintro ⟨r,u,v⟩
      exact ⟨k+1+r,Nat.add_le_add_left ((s r).mp v) _,u⟩
    rintro ⟨r,u,v⟩
    exact ⟨r-(k+1),by rw [Nat.add_sub_of_le (by omega)];exact v,(s _).mpr (by omega)⟩
  have u := g.vertical t
  have v := g.spatial t
  rw [common] at u v
  exact ⟨u.trans e,v.trans e⟩

theorem writeReport (g : Live x) (b : Nat) :
    Reports (writeVeto x b) (Seven.Six.base b+4) := by
  have h := (next g b).send false
  rw [rule] at h
  exact schedule (k:=Seven.Six.base b+1) (d:=3759)
    ⟨g,fun t => (quiet g t).1,h,by decide,by decide⟩ (Seven.Six.readStop b)

theorem readReport (g : Live x) (b : Nat) :
    Reports (readVeto x b) (Seven.Six.base b+4) := by
  have h := (productive g b).command false
  rw [rule] at h
  refine schedule (k:=Seven.Six.base b+2) (d:=9048) (j:=0) (m:=1)
    ⟨g,fun t => (quiet g t).1,h,by decide,by decide⟩ ?_
  intro r
  have a := Seven.Six.readStop b (r+1)
  rw [Seven.Six.onward,rule] at a
  exact a.trans (by omega)

theorem experiment :
    ∃e : Encoding,(∀i : Value,Loaded (e.row (tape i)) program (tape i)) ∧
      ∀b,
        let x := e.row (tape 2)
        Reports (writeVeto x b) (Seven.Six.base b+4) ∧
        Reports (readVeto x b) (Seven.Six.base b+4) := by
  obtain ⟨e,h⟩ := installation program
  exact ⟨e,fun _ => h _,fun b => ⟨writeReport (h _) b,readReport (h _) b⟩⟩

end Rule30.HiddenTile.Holly.Home.Radix.Opcode.Six
