import Rule30.CyclicScanEchoRead

/-! Gather without evaluating source letters in the schedule.
The physical marks always determine which slots contribute dates.
The same clock dates work on the initially empty and live records. -/
namespace Rule30.CyclicScan.Echo
open HiddenTile Ruler
set_option Elab.async false

def sample {α : Type} (f : Nat → List α) (i : Nat) : Nat → List α
  | 0 => []
  | k+1 => f i++sample f (i+1) k

theorem sample.map {α β : Type} (f : Nat → List α) (g : α → β) (i k : Nat) :
    (sample f i k).map g=sample (fun j => (f j).map g) i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [sample,sample,List.map_append,ih]

theorem sample.read (w : Input) (f : Nat → List Bool) (g : Pair → List Bool)
    (e : ∀ u p v, w=u++p::v → f u.length=g p) : sample f 0 w.length=w.flatMap g := by
  have h (u v : Input) (eq : w=u++v) : sample f u.length v.length=v.flatMap g := by
    induction v generalizing u with
    | nil => rfl
    | cons p v ih =>
      have k := ih (u++[p]) (by simp [eq,List.append_assoc])
      rw [List.length_append,show [p].length=1 by rfl] at k
      rw [List.length_cons,sample,e u p v eq,k,List.flatMap_cons]
  exact h [] w rfl

def original (y : Motion) (h : Int) (d m : Nat) :=
  sample (fun i => dataAt (y 27) (rayAt h (d+m) d i+27)) 0 m

def dates (y : Motion) (h : Int) (d m : Nat) :=
  sample (fun i => initialDates y (startAt h d) (tap (d+m) i)) 0 m

def printed (e : Bool) (y : Motion) (h : Int) (d m : Nat) :=
  sample (fun i => blockAt e (y (tap (d+m) i+2)) (startAt h d+2)) 0 m

def stored (e : Bool) (y : Motion) (h : Int) (d m o : Nat) :=
  let n := d+m
  sample (fun i => blockAt e (y (fresh n o)) (rayAt h n d i+↑(fresh n o))) 0 m

def later (e : Bool) (y : Motion) (h : Int) (d m o : Nat) :=
  sample (fun i => blockDates e y (station h d o) (arrival (d+m) o i)) 0 m

variable {y : Motion} {h : Int} {d : Nat} {w : Input}

theorem Bank.first (a : Bank y h d w) (e : Bool) :
    let m := w.length
    original y h d m=w.flatMap emit ∧
    (dates y h d m).map (observe y (startAt h d))=w.flatMap emit ∧
    printed e y h d m=w.flatMap (result e) := by
  dsimp only [original,dates,printed]
  rw [sample.map]
  refine ⟨sample.read _ _ _ ?_,sample.read _ _ _ ?_,sample.read _ _ _ ?_⟩
  · intro u p v f
    exact ((a u p v f).written (by unfold limit;omega)).2.read
  all_goals
    intro u p v f
    have z := (a u p v f).first (t:=tap (d+w.length) u.length)
      (by unfold limit tap;omega) (by unfold tap;omega) e
    rw [rayAt,Int.sub_add_cancel] at z
    first | exact z.1 | exact z.2

theorem Bank.next (a : Bank y h d w) (e : Bool) (o : Nat) (l : o≤d) :
    let m := w.length
    stored e y h d m o=w.flatMap (result e) ∧
    (later e y h d m o).map (observe y (station h d o))=w.flatMap (result e) := by
  dsimp only [stored,later]
  rw [sample.map]
  refine ⟨sample.read _ _ _ ?_,sample.read _ _ _ ?_⟩
  · intro u p v f
    have k := (a u p v f).copy (fresh (d+w.length) o)
      (by unfold fresh limit tap;omega) (by unfold fresh;omega)
    exact k.read e
  intro u p v f
  have k := (a u p v f).serial (t:=arrival (d+w.length) o u.length)
    (by unfold limit arrival tap;omega) (by unfold arrival tap;omega) e
  rw [location] at k
  exact k

end Rule30.CyclicScan.Echo
