import Rule30.LampStopQuintTwinScript
import Rule30.LampStopQuintReceiver

/-!
Finite programs on the dual-input register report to the same
193-site detector. Its all-time law is exact for ordinary runs,
for a replaced operand and for a replaced internal command.
-/
namespace Rule30.LampStop.Quint.Twin.Alarm
open HiddenTile.Restart (Past)
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)
open Borrow.Toggle (Word)
open Grid.Revisit.PhaseCounter
set_option Elab.async false
set_option maxHeartbeats 1800000

def time (n : Nat) := 70*n+7
def origin (d n : Nat) := Dock.port d+8+28*↑n
def cutoff (d n : Nat) := Receiver.cap d-28-280*↑n
def load (d : Nat) (v : List Job) (b : Bool) :=
  field (Receiver.endcap d false) (origin d v.length) v b
def row (v : List Job) (b : Bool) := load (time v.length) v b

variable {x y : Row} {d k : Nat} {b o : Bool} {u v : List Job} {t : Table}

private theorem under {m j : Int} (h : Past y m) (l : m≤j-3) (w : Word) :
    Past (plant j w y) (m-40) := by
  intro i e
  rw [plant,if_pos (by omega)]
  exact h.underneath (j:=j-3) l _ _ i e

theorem west {m : Int} (h : Past y m) (j : Int) (v : List Job)
    (l : m≤j-28*↑v.length-13) : Past (deck y j v) (m-280*↑v.length) := by
  induction v generalizing j with
  | nil => simpa [deck] using h
  | cons a v ih =>
    cases a
    rw [List.length_cons] at l
    rw [deck,install,stock,setup,pre,mid,rear,decode,List.length_cons,
      show m-280*↑(v.length+1:Nat)=m-280*↑v.length-40-40-40-40-40-40-40 by omega]
    intro i u
    rw [put,if_neg (by omega)]
    revert i
    change Past _ _
    apply under _ (by omega)
    apply under _ (by omega)
    apply under _ (by omega)
    apply under _ (by omega)
    have z := ih (j-28) (by omega)
    intro i w
    rw [face,if_pos (by omega)]
    revert i
    change Past _ _
    apply under _ (by omega)
    apply under _ (by omega)
    apply under _ (by omega)
    intro i e
    rw [face,if_pos (by omega)]
    exact z i e

theorem exterior (v : List Job) (b : Bool) :
    Past (row v b) (cutoff (time v.length) v.length) ∧
    (∀i,origin (time v.length) v.length<i → row v b i=false) ∧
    ∀r i,i<origin (time v.length) v.length-13 → row v b i=row v r i := by
  let d := time v.length
  have q := Receiver.bounded d
  have g : Receiver.cap d-28≤origin d v.length-28*↑v.length-13 := by unfold origin;omega
  refine ⟨?_,?_,?_⟩
  · have p := west (Receiver.finite d false) _ _ g
    intro i l
    change i<Receiver.cap d-28-280*↑v.length at l
    change field _ (origin d v.length) _ _ i=_
    rw [field,face,if_pos (by omega)]
    exact p i l
  · intro i l
    rw [row,load,field,face,if_neg (by omega),if_neg (by omega)]
  intro r i l
  rw [row,row,load,load,field,field,face,face,if_pos l,if_pos l]

theorem signal {a : Nat} (h : Fits (run x a) (origin d v.length) (load d v b))
    (l : k+a+time v.length=d) (s : Nat) :
    detector.fires (run x s) ↔ s+k=Dock.date d ∧ eval v b=true := by
  rw [load] at h
  have r := final h
  rw [show origin d v.length-28*↑v.length=Dock.port d+8 by unfold origin;omega,
    ←run_add] at r
  have z := Receiver.release r
  have e : d-k=a+70*v.length+7 := by unfold time at l;omega
  rw [←run_add,←e] at z
  rw [Sentry.reached (k:=k) (d:=d) (by omega) z.1,z.2]
  cases eval v b <;> simp [branch] <;> decide

theorem fires (v : List Job) (b : Bool) (s : Nat) :
    detector.fires (run (row v b) s) ↔ s=Dock.date (time v.length) ∧ eval v b=true :=
  signal (x:=row v b) (b:=b) (v:=v) (d:=time v.length) (k:=0) (a:=0)
    (fun _ _ => rfl) (by omega) s

theorem intervention (u v : List Job) (t : Table) (b o e : Bool) (s : Nat) :
    let d := time (u ++ (t,o) :: v).length
    let j := origin d (u ++ (t,o) :: v).length
    let x := row (u ++ (t,o) :: v) b
    let r := eval u b
    let accept := eval v (output t r e)=true
    (detector.fires (run (put (run x (70*u.length)) (j-28*↑u.length-14) e) s) ↔
      s+70*u.length=Dock.date d ∧ accept) ∧
    (detector.fires (run (override x j u.length (r ^^ e)) s) ↔
      s+(70*u.length+20)=Dock.date d ∧ accept) := by
  let d := time (u ++ (t,o) :: v).length
  let j := origin d (u ++ (t,o) :: v).length
  let x := row (u ++ (t,o) :: v) b
  have q : Fits x j (field (Receiver.endcap d false) j (u ++ (t,o) :: v) b) := fun _ _ => rfl
  have p : j-28*↑u.length-28=origin d v.length := by
    unfold j origin;rw [List.length_append,List.length_cons];omega
  have m := replace_operand q e
  have r := redirect q (eval u b ^^ e)
  rw [p] at m r
  rw [←Bool.xor_assoc,Bool.xor_self,Bool.false_xor] at r
  have l : d=70*u.length+70+time v.length := by
    unfold d time;rw [List.length_append,List.length_cons];omega
  exact ⟨signal (k:=70*u.length) m l.symm s,
    signal (k:=70*u.length+20) r (by omega) s⟩

end Rule30.LampStop.Quint.Twin.Alarm
