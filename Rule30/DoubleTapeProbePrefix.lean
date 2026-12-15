import Rule30.DoubleTapeProbeDebit
import Rule30.DoubleTapeThreeSafe

/-! A short prefix selects one of the four introductory functions.
A delimiter of adjustable length protects all later arithmetic.
Its opening key converts the closed label back into a probe state. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe
open Routing.Op
set_option Elab.async false

def probes : Nat → Row → Row
  | 0,y => y
  | n+1,y => make (probes n y)

def load (n : Nat) (p u : Bool) (y : Row) : Row := fun i =>
  if i< -2 then probes (n+1) y (i+2) else relay p u i

def rotations : Nat → Row → Row
  | 0,y => y
  | n+1,y => Three.make 0 (rotations n y)
def guard (m : Nat) (y : Row) := Three.make 1 (rotations (3*m) y)
def delay (m : Nat) := 404*(3*m+1)

variable {x y : Row} {m n k : Nat} {q p u : Bool}

theorem probes.start (n : Nat) (y : Row) : Pins tape (404*n) (probes n y) := by
  induction n with
  | zero => intro j lo hi;omega
  | succ n ih =>
    rw [probes]
    intro j lo hi
    exact (tape.supply _ hi).trans (make.pins ih _ (by omega) hi)

theorem probes.send (l : Down x (probes (n+1) y)) (a : Mode x (state q)) :
    Down (run x (404*(n+1))) y ∧
    Mode (run x (404*(n+1))) (state (run x (404*n+11) 11)) := by
  induction n generalizing x q with
  | zero => exact Probe.send l a
  | succ n ih =>
    obtain ⟨v,b⟩ := Probe.send (y:=probes (n+1) y) l a
    rw [show 404*(n+1+1)=404+404*(n+1) by omega,
      show 404*(n+1)+11=404+(404*n+11) by omega,run_add,run_add x 404]
    exact ih v b

theorem load.lower : Down (load n p u y) (probes (n+1) y) := by
  intro j hi
  rw [shift,load,if_pos (by omega),show j+ -2+2=j by omega]

theorem load.agree (j : Int) (lo : -2-↑(404*(n+1):Nat)≤j) :
    load n p u y j=relay p u j := by
  rw [load]
  split
  · have a := (relay.ready p u).1 (j+2) (by omega)
    rw [shift,show j+2+ -2=j by omega] at a
    exact ((probes.start (n+1) y _ (by omega) (by omega)).symm.trans a.symm)
  rfl

theorem load.send (n : Nat) (lt : n<4) (p u : Bool) (y : Row) :
    let x := load n p u y
    run x (404*n+11) 11=table p u n ∧
    Down (run x (404*(n+1))) y ∧ Mode (run x (404*(n+1))) (state (table p u n)) := by
  have a := ((relay.ready p u).2.copy (y:=load n p u y) (fun j lo => load.agree _ (by omega)))
  have t := probes.send (n:=n) load.lower a
  have e := Ruler.same (load.agree (n:=n) (p:=p) (u:=u) (y:=y)) (404*n+11)
    (-↑(404*n:Nat)) (by omega)
  rw [Ruler.frame,Ruler.frame,show -↑(404*n:Nat)+↑(404*n+11:Nat)=(11:Int) by omega,
    relay.sample _ _ _ lt] at e
  rw [e] at t
  exact ⟨e,t⟩

theorem load.near (n : Nat) (u : Bool) (y : Row) (j : Int) :
    load n false u y j≠load n true u y j ↔ j=10 := by
  rw [load,load]
  split
  · simp [show j≠10 by omega]
  exact relay.near _ _

theorem load.remote (n : Nat) (p : Bool) (y : Row) (j : Int) :
    load n p false y j≠load n p true y j ↔ j=211 := by
  rw [load,load]
  split
  · simp [show j≠211 by omega]
  exact relay.remote _ _

theorem rotations.pins (n : Nat) (h : Pins x k y) :
    Pins (rotations n x) (404*n+k) (rotations n y) := by
  induction n with
  | zero => simpa [rotations] using h
  | succ n ih => rw [rotations,rotations,show 404*(n+1)+k=404+(404*n+k) by omega]
                 exact Three.make.pins _ ih

theorem guard.pins (m : Nat) (h : Pins x k y) : Pins (guard m x) (delay m+k) (guard m y) := by
  rw [guard,guard,show delay m+k=404+(404*(3*m)+k) by unfold delay;omega]
  exact Three.make.pins _ (rotations.pins _ h)

theorem rotations.mark (n : Nat) (y : Row) (j : Nat) :
    Pins (rotations n y) (404*n) (Three.tape Safe.word (j+1)) := by
  induction n generalizing j with
  | zero => intro i lo hi;omega
  | succ n ih =>
    intro i lo hi
    have e := Three.tape.supply Safe.word (j+1) i hi
    rw [show Safe.word (j+1)=0 by simp [Safe.word]] at e
    exact (Three.make.pins 0 (ih (j+1)) i (by omega) hi).trans e.symm

theorem guard.mark (l : Down x (guard m y)) : Safe.Mark (3*m) x := by
  intro i lo hi
  have a := rotations.mark (3*m) y 0
  have e := Three.tape.supply Safe.word 0 i hi
  exact (l i hi).trans ((Three.make.pins 1 a i (by unfold Safe.size at lo;omega) hi).trans e.symm)

theorem rotations.send {s : State} (l : Down x (rotations (3*m) y)) (h : Mode x s) :
    Down (run x (404*(3*m))) y ∧ Mode (run x (404*(3*m))) s := by
  induction m generalizing x with
  | zero => exact ⟨l,h⟩
  | succ m ih =>
    rw [show 3*(m+1)=3*m+1+1+1 by omega,rotations,rotations,rotations] at l
    obtain ⟨a,b⟩ := l.send h
    obtain ⟨c,d⟩ := a.send b
    obtain ⟨e,f⟩ := c.send d
    have three (q : State) : Three.next 0 (Three.next 0 (Three.next 0 q))=q := by
      decide +revert +kernel
    rw [three] at f
    rw [show 404*(3*(m+1))=404+(404+(404+404*(3*m))) by omega,run_add,run_add,run_add]
    exact ih e f

theorem guard.send (l : Down x (guard m y)) (h : Mode x (closed q)) :
    Down (run x (delay m)) y ∧ Mode (run x (delay m)) (state q) := by
  obtain ⟨a,b⟩ := Down.send (k:=1) (y:=rotations (3*m) y) l h
  rw [show Three.next 1 (closed q)=state q by cases q <;> decide] at b
  rw [show delay m=404+404*(3*m) by unfold delay;omega,run_add]
  exact rotations.send a b

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe
