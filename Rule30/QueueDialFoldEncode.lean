import Rule30.QueueDialFoldClock

/-! The forward shift leaves a finite patch with the same two
periodic backgrounds. An arbitrary depth function of label length
gives a single effective encoding. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
open Compass.Pulse (Word)
open QueueVeto
open Tower.Sentry.Canal

private theorem west {x : Row} {a : Int} (h : Lower x a 0) (s : Nat) :
    Lower (run x s) (a-41*↑(12*s:Nat)) 0 := by
  have z : Lower (lay 0 s 0) 0 s := Tower.Sentry.Canal.lower _ _ _
  have e := (Coupler.downstream z (12*s)).phase (u:=0) (by omega)
  intro i
  have r := e i
  rw [show (0:Int)-41*↑(12*s:Nat)-↑i=0-↑(41*(12*s)+i:Nat) by omega,z] at r
  rw [show a-41*↑(12*s:Nat)-↑i=a-↑(41*(12*s)+i:Nat) by omega,
    h.unreached _ _ (by omega),r]

private theorem east {x : Row} {a : Int} (h : ∀i>a,x i=false) (s : Nat) :
    ∀i>a+↑s,run x s i=false := by
  induction s with
  | zero => exact fun i l => h _ (by omega)
  | succ s ih =>
    intro i l
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)];rfl

variable (p : Frontier.Route) (q : Request)
def floor := Frontier.floor p q.w q.b-41*↑(12*delta q:Nat)
def roof := Frontier.roof p q.w q.b+↑(delta q)
def spanCells := (roof p q-floor p q).toNat

theorem left : Lower (start p q) (floor p q) 0 :=
  west (Frontier.left p q.w q.b) (delta q)

theorem right (i : Int) (l : roof p q<i) : start p q i=false :=
  east (Frontier.right p q.w q.b) (delta q) i l

def select (D : Nat → Nat) (v : Word) :=
  request (D v.tail.length) v.tail (v.headD false)
def encode (f : Word → Request) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start u := floor p (f u)+1
  data u := List.ofFn fun i : Fin (spanCells p (f u)) =>
    start p (f u) (floor p (f u)+1+↑i.val)

theorem installed (f : Word → Request) (u : Word) :
    (encode p f).row u=start p (f u) := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  generalize f u=q
  by_cases h : i≤floor p q
  · rw [if_pos (by omega),wall_read]
    have z := left p q (floor p q+1-i-1).toNat
    rw [show floor p q-↑(floor p q+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show floor p q+1+↑(i-(floor p q+1)).toNat=i by omega]
  rename_i g
  simp only [List.length_ofFn,spanCells] at g
  rw [right p q i (by omega)]
  simp [Period.read]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
