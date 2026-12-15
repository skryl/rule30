import Rule30.DoubleRelayFoldParity

/-!
A single finite-patch input for each pair of naturals. X and Y
are the two symbol counts. The low bit is physically independent
of the entire bank, including all later return transfers.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare hiding low
open Wire (low origin horizon)

def width (a y : Nat) := (Part.opening a y).tape.length
def input (a y : Nat) : Row := Wire.board (width a y) (Part.opening a y).tape (low y)
def date (a y : Nat) := Window.date (horizon (width a y))
def size (a y : Nat) := (Wire.site (width a y) (width a y)-7).toNat
def seed (w : List Bool) := input (w.count true) (w.count false)
def length (w : List Bool) := size (w.count true) (w.count false)

variable (a y : Nat)

theorem supply : Wire.At (width a y) (input a y) (Part.opening a y).tape (low y) :=
  Wire.loaded rfl

theorem install : sim.Rel (begin a y) (input a y) := by
  rw [←Part.initial]
  exact ⟨width a y,start (supply a y)⟩

theorem armed : Armed (input a y) origin := Window.armed (supply a y).openKey.1

theorem signal : Window.Report (input a y) (answer a y) (date a y) := by
  rw [←output];exact (supply a y).report

theorem cost :
    ↑(size a y)=Wire.site (width a y) (width a y)-7 ∧
    3*size a y≤365*width a y+456 ∧
    3*date a y≤715*width a y+939 ∧
    width a y≤20*a+25*(y/4)+7 := by
  have u : horizon (width a y)=13*width a y := rfl
  have r := Window.bounds (horizon (width a y))
  have p := Window.pinLarge (horizon (width a y))
  have z : width a y≤20*a+25*(y/4)+7 := area a y
  unfold size date Wire.site Window.center;omega

theorem edge : Wire.East (input a y) (8+↑(size a y)) := by
  have r : Wire.East (input a y) (Wire.right (width a y) (width a y)) := (supply a y).east
  rw [Wire.right,Nat.sub_self,Int.natCast_zero,Int.mul_zero,Int.add_zero] at r
  rw [show 8+↑(size a y)=Wire.site (width a y) (width a y)+1 by have := (cost a y).1;omega]
  exact r

theorem paired (n : Nat) :
    input a (2*n+1)=Recurrent.toggle (input a (2*n)) (Wire.site (width a (2*n)) (width a (2*n))) := by
  have p : Part.opening a (2*n+1)=Part.opening a (2*n) := by
    rw [Part.opening,Part.opening,show (2*n+1)/4=2*n/4 by omega,
      show (2*n+1)/2=2*n/2 by omega]
  have b : low (2*n+1)=true := decide_eq_true (by omega)
  have c : low (2*n)=false := decide_eq_false (by omega)
  funext j
  simp only [input,width,p,b,c,Recurrent.toggle,Wire.board]
  by_cases l : j=Wire.site (width a (2*n)) (width a (2*n))
  · unfold width at l;subst j;simp
  unfold width at l;simp [l]

def encoder : Encoding where
  left := Rounds.left
  right := ⟨[false],by decide⟩
  start _ := origin
  data w := List.ofFn fun i : Fin (length w) => seed w (origin+↑i.val)

theorem row (w : List Bool) : encoder.row w=seed w := by
  funext i
  rw [Encoding.row]
  dsimp only [encoder]
  split
  · rename_i h
    rw [seed,(armed _ _).1 i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin+↑(i-origin).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn,length] at h
  rw [seed,(edge _ _).far _ (by have : origin=9 := rfl;omega)]
  simp [Period.read]

theorem pair :
    let x := encoder.row (Wire.word a y)
    let t := date a y
    x=input a y ∧
    (Halts (step table) (stopped table) (begin a y) ↔ Window.alarm.eventually x) ∧
    (Window.alarm.eventually x ↔ Column.detects x) ∧
    (Column.detects x ↔ answer a y=true) ∧
    (answer a y=true → Column.initialPair x t ∧ Window.alarm.fires (run x t) ∧
      ∀ i<t, ¬Window.alarm.fires (run x i)) := by
  have u : encoder.row (Wire.word a y)=input a y := by
    rw [row,seed];simp [Wire.word,List.count_replicate]
  have d := signal a y
  rw [u]
  exact ⟨rfl,sim.correct (install a y),d.ever.trans d.hears.symm,d.hears,
    fun e => ⟨(d.sound e).1,(d.sound e).2,d.quiet⟩⟩

theorem unary : Column.detects (encoder.row (List.replicate y false)) ↔ tm y=true := by
  rw [←initial]
  exact (pair 0 y).2.2.2.1

theorem irregular (b p : Nat) (e : 0<p) :
    ¬∀ n≥b,Column.detects (encoder.row (List.replicate (n+p) false)) ↔
      Column.detects (encoder.row (List.replicate n false)) := by
  intro u
  apply aperiodic b p e
  intro n l
  rw [Bool.eq_iff_iff,←unary,←unary]
  exact u n l

end Rule30.Two.Feedback.Five.Watch.Fold
