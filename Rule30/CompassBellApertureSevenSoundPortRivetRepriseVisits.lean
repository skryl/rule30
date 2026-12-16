import Rule30.CompassBellApertureSevenSoundPortRivetRepriseBoard

/-! All visits on both stationary boards are genuine raw commands.
This also holds arbitrarily long after the receiver closes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise
open Compass.Pulse (Word)
open Flare.Focus

variable (w : Word) (k n : Nat) (b : Bool)

def value (i : Nat) := Path.state prog (tape w b) i
def visit (i : Nat) := (clock w k n b).row (elapsed w b i)
def parses (i : Nat) (r : Word) :=
  (clock w k n b).parse (visit w k n b i) (3*i) r=true

theorem raw : (clock w k n b).Loaded prog := (slot w k n).loaded _
theorem origin : (clock w k n b).E=Queue.launch 0 (tape w b) := rfl
theorem actual (i : Nat) : visit w k n b i=Ruler.frame (board w k n b) (tick w k n b i) := rfl

theorem table (i : Nat) :
    (clock w k n b).table (Fast.shape prog).sum (visit w k n b i)=Fast.raw prog :=
  (clock w k n b).rawRead (raw w k n b) _

theorem command (i : Nat) :
    let c := clock w k n b
    let r := elapsed w b i
    let s := value w b i
    c.State s r ∧ parses w k n b i s.tape ∧
      ∃ d,0<d ∧ (∀a,c.RawMove (Fast.shape prog) (c.row r) a ↔ a=d) ∧
        r+d=elapsed w b (i+1) ∧ c.State (CTS.next s) (r+d) :=
  Path.move (raw w k n b) (origin w k n b) (live w b _)

theorem unique (i j : Nat) (r : Word) :
    (clock w k n b).parse (visit w k n b i) j r=true ↔ j=3*i ∧ r=(value w b i).tape :=
  (clock w k n b).parsed (n:=elapsed w b i) (Path.reaches (live w b i)).2 j r

theorem earlier {i l : Nat} (a : i<l) : tick w k n b i<tick w k n b l :=
  Nat.mul_lt_mul_of_pos_left
    (Path.earlier (raw w k n b) (origin w k n b) (live w b _) a) (clock w k n b).positive

theorem measure (i : Nat) : i≤tick w k n b i := by
  induction i with
  | zero => omega
  | succ i ih => exact Nat.le_trans (Nat.succ_le_succ ih) (earlier w k n b (Nat.lt_succ_self i))

theorem firstPair : parses w k n true (delay w+13)
    (true::true::false::Siren.encode [false,true,false]) :=
  (unique w k n true _ _ _).mpr ⟨rfl,(first w).symm⟩

theorem repeated (m : Nat) :
    parses w k n true (copyAt w m) (true::rest m) :=
  (unique w k n true _ _ _).mpr ⟨rfl,(retry w m).symm⟩

theorem allFlags (m : Nat) :
    parses w k n true (stage w m) (List.replicate (m+2) Siren.flag).flatten := by
  refine (unique w k n true _ _ _).mpr ⟨rfl,?_⟩
  change _=(Siren.after (start w true) (stage w m)).tape
  rw [copies,←Siren.rawTrain]
  rfl

theorem cycling (m : Nat) :
    parses w k n false (delay w+12*m) (Siren.encode [false,true,false]) ∧
    parses w k n false (delay w+12*m+5)
      (false::false::false::Siren.encode [false,false,true,false]) := by
  refine ⟨(unique w k n false _ _ _).mpr ⟨rfl,?_⟩,
    (unique w k n false _ _ _).mpr ⟨rfl,(writing w m).symm⟩⟩
  change _=(Siren.after (start w false) (delay w+12*m)).tape
  rw [ordinary]
  rfl

theorem ordinaryOnly (i j : Nat) (r : Word)
    (e : (clock w k n false).parse (visit w k n false i) j r=true) : ¬Siren.Burst r := by
  rw [((unique w k n false i j r).mp e).2]
  exact noPair w i

end Reprise

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
