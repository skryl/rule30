import Rule30.GridRevisitPhaseWheelRaw
import Rule30.TrackSpoolDuoAction

/-!
A compact physical controller for Duo actions. Each step uses a
fixed amount of Wheel stock. It acts on the previous physical state
and contributes no initial copy of that state. At every boundary
two neighboring cells expose the accumulated pair. The final
193-site detector fires at most once, with an exact time.
-/
namespace Rule30.LampStop.Bank
open TrackSpool.Quad (Q)
open TrackSpool.Duo (Action advance)
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past)
set_option Elab.async false
set_option maxHeartbeats 1800000

def zero : Q := ⟨false,false⟩
def pack (q : Q) : Fin 4 := if q.hi then (if q.lo then 0 else 1) else if q.lo then 2 else 3
def unpack (i : Fin 4) : Q := ⟨!i.val.testBit 0,!i.val.testBit 1⟩
def move (a : Action) (i : Fin 4) := pack (advance a (unpack i))
def scan (q : Q) : List Action → Q
  | [] => q
  | a::v => scan (advance a q) v
def orders (v : List Action) := v.flatMap fun a => Wheel.compile (move a)
def test (f : Q → Bool) (i : Fin 4) : Fin 4 := if f (unpack i) then 1 else 0
def judge (f : Q → Bool) := Wheel.compile (test f)
def script (v : List Action) (f : Q → Bool) := orders v ++ judge f
def board (q : Q) (v : List Action) (f : Q → Bool) := Wheel.install (pack q) (script v f)
def width (l : Nat) := 8*l+8
def time (l : Nat) := 2647*width l+6106
def date (l : Nat) := Dock.date (time l)
def port (n l : Nat) := Wheel.origin (time n) (width l)
def stamp (i : Nat) := 21176*i
def pair (x : Row) (n i l : Nat) : Q :=
  let y := run x (stamp i+35)
  let j := port n l
  ⟨y (j+34),y (j+33)⟩

theorem inverse (q : Q) : unpack (pack q)=q := by
  rcases q with ⟨a,b⟩;cases a <;> cases b <;> rfl

theorem low (q : Q) : (!(pack q).val.testBit 0)=q.lo :=
  congrArg Q.lo (inverse q)
theorem high (q : Q) : (!(pack q).val.testBit 1)=q.hi :=
  congrArg Q.hi (inverse q)

theorem join (u v : List Action) (q : Q) : scan q (u++v)=scan (scan q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,scan,scan,ih]

theorem append (u v : List Wheel.Op) (s : Fin 4) :
    Wheel.execute (u++v) s=Wheel.execute v (Wheel.execute u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,Wheel.execute,Wheel.execute,ih]

theorem count (v : List Action) : (orders v).length=8*v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [orders,List.flatMap_cons,List.length_append,Wheel.size,←orders,ih,
      List.length_cons];omega

theorem total (v : List Action) (f : Q → Bool) :
    (script v f).length=width v.length := by
  rw [script,List.length_append,count,judge,Wheel.size,width]

theorem act (q : Q) (v : List Action) : Wheel.execute (orders v) (pack q)=pack (scan q v) := by
  induction v generalizing q with
  | nil => rfl
  | cons a v ih =>
    rw [orders,List.flatMap_cons,append,Wheel.correct,move,inverse,←orders,ih,scan]

theorem fires (q : Q) (v : List Action) (f : Q → Bool) (t : Nat) :
    detector.fires (run (board q v f) t) ↔ t=date v.length ∧ f (scan q v)=true := by
  rw [board,Wheel.fires,Wheel.steps,total,script,append,act,judge,Wheel.correct,test,inverse,date,time]
  cases f (scan q v) <;> simp

theorem fixed (q : Q) (v : List Action) (f : Q → Bool) :
    Past (board q v f) (Wheel.limit (time v.length) (width v.length)) ∧
    ∀ r,port v.length v.length+122≤r → board q v f r=false := by
  have e := Wheel.fixed (pack q) (script v f)
  dsimp only [Wheel.steps] at e
  rw [total] at e
  exact e

theorem ready (q : Q) (u v : List Action) (f : Q → Bool) :
    let n := (u++v).length
    let y := run (board q (u++v) f) (stamp u.length)
    let j := port n v.length
    Wheel.Edge y j .a (pack (scan q u)) ∧
      ∀r,r<j → y r=Wheel.west (time n) (script v f) r := by
  have d : orders u++script v f=script (u++v) f := by
    simp only [script,orders,List.flatMap_append,List.append_assoc]
  have e := Wheel.through (pack q) (orders u) (script v f)
  dsimp only [Wheel.steps] at e
  rw [d,total,count,total,act,←Nat.mul_assoc] at e
  exact e

theorem running (q : Q) (u v : List Action) (f : Q → Bool) :
    let n := (u++v).length
    let y := run (board q (u++v) f) (stamp u.length)
    let j := port n v.length
    Wheel.Raw.Ready y j (pack (scan q u)) := by
  obtain ⟨h,w⟩ := ready q u v f
  have l : (script v f).length≠0 := by rw [total,width];omega
  obtain ⟨op,r,d⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0<(script v f).length))
  rw [Wheel.west,total,d,Wheel.tape] at w
  exact Wheel.Raw.active h w

theorem read (q : Q) (u v : List Action) (f : Q → Bool) :
    pair (board q (u++v) f) (u++v).length u.length v.length=scan q u := by
  obtain ⟨a,b⟩ := (running q u v f).shows
  rw [pair,run_add,a,b,low,high]

end Rule30.LampStop.Bank
