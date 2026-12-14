import Rule30.CompassEastRay
import Rule30.CompassField

/-!
At the selected site two control rays perform any unary Boolean
operation on the arriving positive-count flag. The same preparation
works for all counts and arbitrary bits beyond each profile.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Relay
open Ruler
open Motion (Tape Left)
open Wake.Write (Command)
open Dispatch (makeColumn)

def size (k : Nat) := 78+9*k

def mid (o : Command) (k t : Nat) := stock t (ray k+1) ^^ o.replace

def low (o : Command) (k : Nat) :=
  makeColumn (tick k) (o.datum ^^ o.replace) (mid o k) (fun t => stock t (ray k+2))

def header (o : Command) (k d : Nat) :=
  if d+2<size k then patch (-1-d)
  else if d+2=size k then mid o k 0 else low o k 0

def column (o : Command) (k : Nat) (w : Tape) : Nat → Tape
  | 0 => mid o k
  | 1 => low o k
  | d+2 => makeColumn (tick k+1) (arm w d)
      (column o k w (d+1)) (column o k w d)

def issue (o : Command) (k : Nat) (w : Tape) (d : Nat) :=
  if d<size k then header o k d else column o k w (d-size k+2) 0

def ReadyAt (o : Command) (k c : Nat) (w : Tape) (x : Row) :=
  Ready c (issue o k w) x

variable {o : Command} {x : Row} {k c : Nat} {w : Tape} {t : Nat}

theorem ReadyAt.same (h : ReadyAt o k c w x) (j : Int) (lo : ray k+2≤j) :
    x j=loadRow x j := by
  rw [loadRow]
  split
  · unfold ray at lo
    have e := h.2 (-1-j).toNat
    unfold size at *
    rw [show (-1:Int)-↑(-1-j).toNat=j by omega,issue,header,size,
      if_pos (by omega),if_pos (by omega),show (-1:Int)-↑(-1-j).toNat=j by omega] at e
    exact e
  rfl

theorem ReadyAt.start (h : ReadyAt o k c w x) :
    x (ray k+1)=mid o k 0 ∧ x (ray k)=low o k 0 := by
  have e := h.2 (size k-2)
  have f := h.2 (size k-1)
  have a : 2≤size k := by unfold size;omega
  rw [show (-1:Int)-↑(size k-2:Nat)=ray k+1 by unfold size ray;omega,
    issue,if_pos (by omega),header,if_neg (by omega),if_pos (by omega)] at e
  rw [show (-1:Int)-↑(size k-1:Nat)=ray k by unfold size ray;omega,
    issue,if_pos (by omega),header,if_neg (by omega),if_neg (by omega)] at f
  exact ⟨e,f⟩

theorem ReadyAt.middle (h : ReadyAt o k c w x) (le : t≤tick k) :
    frame x t (ray k+1)=mid o k t := by
  have e := Pulse.unique (x:=x) (y:=loadRow x) (j:=ray k+1)
    (fun j hj => h.same j (by omega)) t
  have v : frame (loadRow x) t (ray k+1)=stock t (ray k+1) := by
    by_cases eq : t=tick k
    · subst t
      rw [(edge h.1 k).2.1,stock,bit.same (j:=92) (by unfold ray tick;omega)]
      decide
    exact clear h.1 k _ (by omega) _ (by omega)
  have r := clear h.1 k 0 (by unfold tick;omega) (ray k+1) (by omega)
  rw [origin] at r
  rw [h.start.1,r,mid,v] at e
  have g (a b c d : Bool) (z : (a ^^ b)=(c ^^ d ^^ c)) : a=(b ^^ d) := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all
  exact g _ _ _ _ e

theorem ReadyAt.lower (h : ReadyAt o k c w x) (le : t≤tick k) :
    frame x t (ray k)=low o k t := by
  induction t with
  | zero => rw [origin,h.start.2]
  | succ t ih =>
    have e := Ruler.same (a:=ray k+2) h.same t (ray k+2) (by omega)
    rw [add,Rotor.tick,ih (by omega),h.middle (by omega),e,
      clear h.1 k _ (by omega) _ (by omega),low,makeColumn.step _ _ _ _ (by omega)]

theorem ReadyAt.inputs (h : ReadyAt o k c w x) :
    run x (tick k) (site k-1)=(o.datum ^^ o.replace) ∧
    run x (tick k) (site k)=o.replace ∧
    run x (tick k) (site k+1)=positive c := by
  have e := h.lower (Nat.le_refl _)
  have a := h.middle (Nat.le_refl _)
  have b := Ruler.same (a:=ray k+2) h.same (tick k) (ray k+2) (by omega)
  rw [low,makeColumn.end_at,frame,show ray k+↑(tick k)=site k-1 by unfold ray tick site;omega] at e
  rw [mid,stock,bit.same (j:=92) (by unfold ray tick;omega),
    show bit 92=false by decide,Bool.false_xor,frame,
    show ray k+1+↑(tick k)=site k by unfold ray tick site;omega] at a
  rw [(edge h.1 k).2.2,frame,
    show ray k+2+↑(tick k)=site k+1 by unfold ray tick site;omega] at b
  exact ⟨e,a,b⟩

theorem ReadyAt.answer (h : ReadyAt o k c w x) :
    run x (tick k+1) (site k)=o.result (positive c) := by
  have a := h.inputs
  rw [run,Rule30.step,localRule,a.1,a.2.1,a.2.2,Command.result]
  cases o.replace <;> cases o.datum <;> cases positive c <;> decide

end Rule30.Rotor.Front.Pair.Compass.Port.Relay
