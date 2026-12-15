import Rule30.TwoSixFinalRun

/-!
One edit at any live handoff. The detector is already installed and
survives the intervention, even one performed after the very last
record bit. A change at the first handoff selects the entire record.
-/
namespace Rule30.Two.Six.Final
open Ruler Chain
open Cell (Job)
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm (detector src)
open Duplex.Signed (residual revise)

variable {m : Nat} (z : Job m) {k : Nat}

def edit (k : Nat) (b : Bool) := alternate (watch z) (startAt z) k b
def rest (k : Nat) := 8*(size z-k)+7

theorem single (k : Nat) (b : Bool) (i : Int) (h : i≠position (startAt z) k) :
    edit z k b i=run (watch z) (time k) i := sole _ _ _ _ _ h

theorem edited (h : k≤size z) (b : Bool) :
    let w := edit z k b
    (detector.eventually w ↔ z.alarm b=true) ∧
    (∀ r, time k+r<deadline z → ¬detector.fires (run w r)) ∧
    (detector.fires (run w (deadline z-time k)) ↔ z.alarm b=true) := by
  have eq : time k+rest z k=8*n z := by unfold rest time n;omega
  have a : addr (startAt z) k=src (n z)+2*rest z k := by
    rw [addr,location];unfold rest;omega
  have j : position (startAt z) k=src (n z)+2*rest z k+↑(time k) := by
    rw [← a];unfold position time addr;omega
  have s := (((ready z).1.suffix h).redirect b).finish
  dsimp only [stage] at s
  rw [replace,if_pos rfl,pick_alarm,← add,
    show addr (addr (startAt z) k) (size z-k)-14=src (n z) by rw [addr,a];unfold rest;omega,a] at s
  have g : frame (Duplex.change (frame (physical z) (time k)) (src (n z)+2*rest z k) b)
    (rest z k) (src (n z)+1)=true := s.2
  have v := residual (signal z).2 eq b g
  have y : frame (Duplex.change (frame (physical z) (time k)) (src (n z)+2*rest z k) b)
    (rest z k) (src (n z))=z.alarm b := s.1
  dsimp only at v
  rw [y] at v
  dsimp only [edit,alternate]
  rw [j,installed]
  exact v

theorem remaining (b : Bool) (i : Nat) (h : k+i<size z) :
    run (edit z k b) (8*(i+1)) (position (startAt z) (k+i+1)+4)=pick (bus z (k+i)) b := by
  let x := physical z
  let j := startAt z
  let y := replace (stage (frame x 1) k) (addr j k) b
  have r := (ready z).1.bus.intervene h b
  let atRay := addr (addr j k) (i+1)+4
  have lower : src (n z)≤atRay := by
    unfold atRay j
    rw [addr,addr,location];omega
  have eq (u : Int) (l : atRay≤u) : edit z k b (↑(time k)+u)=y u := by
    have a : ↑(time k)+u=position (startAt z) k ↔ u=addr j k := by
      unfold time position addr j;omega
    change replace _ _ _ _=replace _ _ _ _
    rw [replace,replace,stage,← add,← upper z _ _ (by omega),frame]
    simp only [a]
    rw [Int.add_comm]
    rfl
  have d := Tile.cone (edit z k b) y (time k) (atRay+↑(8*(i+1):Nat)) (8*(i+1))
    (fun u lo _ => eq u (by omega))
  rw [show position (startAt z) (k+i+1)+4=↑(time k)+(atRay+↑(8*(i+1):Nat)) by
    unfold atRay j position addr time;omega,d]
  exact r

def forced (b : Bool) (i : Nat) :=
  run (edit z 0 b) (8*(i+1)) (position (startAt z) (0+i+1)+4)

theorem chosen (b : Bool) : Shows z (forced z b) b := by
  intro i l
  simpa only [Nat.zero_add,forced] using remaining z (k:=0) b i (by omega)

theorem response (v : Allowed z.xs) (b : Bool) :
    decode (forced z b) m z.xs.length=(z.label b,sweep (Cell.active z.mode b) 0 z.xs) ∧
      (detector.eventually (edit z 0 b) ↔ (forced z b) 1=true) :=
  ⟨(chosen z b).result v,by rw [(chosen z b).halt];exact (edited z (Nat.zero_le _) b).1⟩

end Rule30.Two.Six.Final
