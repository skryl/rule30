import Rule30.WatchHeadCanalForkHead
import Rule30.WatchHeadCanalForkEdits
import Rule30.WatchHeadCanalForkNormal

/-! Direct tests on the three occupied launches. The 11 case
has an honest limitation. Its flip invalidates the moving mark but
the fixed alarm time is unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
open Fast (Clock)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def cut (c : Clock) (r t : Nat) :=
  flip (run c.x t) (c.tap r+↑t)

def viewed (c : Clock) (r t d : Nat) : Row :=
  fun i => run (cut c r t) d (i+↑(t+d))

theorem contrast {c : Clock} {r t d m : Nat} (p : t+d=c.P*m) :
    Rightmost (viewed c r t d) (c.row m) (c.tap r) := by
  have h : Rightmost (cut c r t) (run c.x t) (c.tap r+↑t) := by
    constructor
    · rw [cut,flip,trial,if_pos rfl];simp
    intro i g
    rw [cut,flip,trial,if_neg (by omega)]
  have q := h.after d
  rw [←run_add,show c.tap r+↑t+↑d=c.tap r+↑(t+d:Nat) by omega] at q
  rw [Clock.row,←p]
  exact ⟨q.1,fun i g => q.2 _ (by omega)⟩

theorem flipValue (c : Clock) (r t : Nat) :
    cut c r t (c.tap r+↑t)=(!run c.x t (c.tap r+↑t)) := by
  rw [cut,flip,trial,if_pos rfl]

def MarkEdit (c : Clock) (r m t : Nat) : Prop :=
  let p := c.tap r+↑t
  c.P*m=t ∧ c.Mark 2 1 (c.row m) ∧ run c.x t p=true ∧
    cut c r t p=false ∧ ¬c.Mark 2 1 (viewed c r t 0)

private theorem verified {c : Clock} {j m t : Nat} {w : List Bool}
    (q : c.P*m=t) (e : c.E+m=launch j (true::w)) (p : c.Mark 2 1 (c.row m))
    (v : c.row m (c.tap (j+1))=true) : MarkEdit c (j+1) m t := by
  have i : run c.x t (c.tap (j+1)+↑t)=true := by rw [←q]; exact v
  refine ⟨q,p,i,?_,noMark e (contrast (m:=m) (t:=t) (d:=0) (by omega)) _ _⟩
  exact (flipValue c (j+1) _).trans (by rw [i];rfl)

variable (n : Nat)

theorem direct (a : Bool) :
    MarkEdit (sender n a true) 4 (first a) (2*first a) := by
  apply verified (j:=3) (w:=rest a) rfl
  · exact (firstPass n a true).2.2.2.2.2
  · exact (firstState n a true).2.1.mpr rfl
  exact (letters n a true).2.2

theorem delayed : MarkEdit (sender n true false) 10 3545 7090 := by
  refine verified (c:=sender n true false) (m:=3545) (t:=7090) (j:=9) (w:=[]) (by rw [show (sender n true false).P=2 from rfl]) ?_ ?_ ?_
  · exact (further n).2.2.2.2.2
  · exact (generated n).2.1
  exact (generation n).2.2.2

theorem cutFour (a b : Bool) (t : Nat) :
    cut (sender n a b) 4 t=edit n a b t 17 := by
  rw [cut,(address n a b).2];rfl

theorem cutSeven (t : Nat) :
    cut (sender n true false) 7 t=edit n true false t 7 := by
  rw [cut,(later n).1];rfl

theorem cutTen (t : Nat) :
    cut (sender n true false) 10 t=edit n true false t 0 := by
  rw [cut,(later n).2,edit,Int.natCast_zero,Int.add_zero];rfl

theorem earlyVeto :
    let c := sender n false true
    Watched.Control.First c.x (1036049+129*n) ∧ MarkEdit c 4 3 6 ∧
    ¬Watched.alarm.eventually (cut c 4 6) := by
  refine ⟨early n,direct n false,?_⟩
  rw [cutFour]
  exact blocked n

theorem lateVeto :
    let c := sender n true false
    Watched.Control.First c.x (1063869+129*n) ∧ MarkEdit c 10 3545 7090 ∧
    ¬Watched.alarm.eventually (cut c 10 7090) := by
  refine ⟨late n,delayed n,?_⟩
  rw [cutTen]
  exact child n

theorem survives :
    let c := sender n true true
    Watched.Control.First c.x (1036192+129*n) ∧ MarkEdit c 4 385 770 ∧
    Watched.Control.First (cut c 4 770) (1036192+129*n-770) := by
  refine ⟨both n,direct n true,?_⟩
  rw [cutFour,show 1036192+129*n-770=1035422+129*n by omega]
  exact bypass n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
