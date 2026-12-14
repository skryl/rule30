import Rule30.CompassStation

/-!
Station programs compose without resupplying data or rewriting a row.
One finite preparation works for both inputs and arbitrary right
surroundings. The same holds for endlessly repeated itineraries.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Trip
open Motion (Tape)
open Wake.Write (Command)
open Ruler
open FiniteDriver (Machine)

structure Slot where
  distance : Nat
  instruction : Command
  deriving DecidableEq

abbrev Journey := List Slot

def elapsed : Journey → Nat
  | [] => 0
  | a::p => duration a.distance+elapsed p

def result : Journey → Bool → Bool
  | [], b => b
  | a::p, b => result p (a.instruction.result b)

def supply : Journey → Tape → Tape
  | [], w => w
  | a::p, w => load a.distance a.instruction (supply p w)

def compile : Journey → Machine
  | [] => Machine.identity
  | a::p => (machine a.distance a.instruction).comp (compile p)

def row (w : Tape) (b : Bool) (y : Tape) : Row := fun j =>
  if j<149 then arm w (148-j).toNat else if j=149 then b else y (j-150).toNat

variable {p q : Journey} {a : Slot} {x : Row} {w : Tape} {b : Bool} {y : Tape}

theorem ready (w : Tape) (b : Bool) (y : Tape) :
    Station w (row w b y) ∧ row w b y 149=b := by
  refine ⟨fun d => ?_,rfl⟩
  rw [row,if_pos (by omega),show ((148:Int)-(148-d)).toNat=d by omega]

theorem compile_ok (p : Journey) (w : Tape) : (compile p).run w=supply p w := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [compile,Machine.combine,machine_ok,ih,supply]

theorem compose (p q : Journey) (w : Tape) : supply (p++q) w=supply p (supply q w) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.cons_append,supply,ih,supply]

theorem execute (p : Journey) (h : Station (supply p w) x) :
    Station w (run x (elapsed p)) ∧ run x (elapsed p) 149=result p (x 149) := by
  induction p generalizing x with
  | nil => exact ⟨h,rfl⟩
  | cons a p ih =>
    have e := Station.step (n:=a.distance) (o:=a.instruction) (w:=supply p w) h
    rw [elapsed,run_add,result,←e.2]
    exact ih e.1

theorem visit (p : Journey) (a : Slot) (q : Journey) (h : Station (supply (p++a::q) w) x) :
    Station (load a.distance a.instruction (supply q w)) (run x (elapsed p)) ∧
    run x (elapsed p) 149=result p (x 149) := by
  rw [compose] at h
  exact execute p h

def finish (p : Journey) (d : Nat) :=
  let t := elapsed p+838
  stock t (-1-d-t)

def start (p : Journey) (b : Bool) (y : Tape) := row (supply p (finish p)) b y

theorem left (p : Journey) (b : Bool) (y : Tape) (j : Int)
    (lt : j< -25*↑(elapsed p+838:Nat)) : start p b y j=stock 0 j := by
  let t := elapsed p+838
  apply recover_left _ t (-↑t) _ _ (by unfold t;omega)
  intro i lo
  have a := ((execute p (ready (supply p (finish p)) b y).1).1.enter).2 (-1-i-t).toNat
  rw [←run_add,show (-1:Int)-↑(-1-i-t).toNat=i+t by omega,finish,
      show (-1:Int)-↑(-1-i-t).toNat=i+t by omega,Int.add_sub_cancel] at a
  exact a

theorem see (p : Journey) (a : Slot) (q : Journey) (b : Bool) (y : Tape) :
    let z := run (start (p++a::q) b y) (elapsed p)
    Station (load a.distance a.instruction (supply q (finish (p++a::q)))) z ∧
    z 149=result p b := visit p a q (ready _ b y).1

def forever (p : Journey) (b : Bool) (y : Tape) := row (compile p).source b y

theorem cycle (h : p≠[]) : (compile p).source=supply p (compile p).source := by
  rw [←compile_ok]
  symm
  apply Machine.fixed
  cases p with
  | nil => contradiction
  | cons a p => exact (delayed a.distance a.instruction).comp _

theorem repeats (h : p≠[]) (b : Bool) (y : Tape) (i : Nat) :
    let x := forever p b y
    let z := run x (elapsed p*i)
    Station (compile p).source z ∧ run x (elapsed p*(i+1)) 149=result p (z 149) := by
  have step (j : Nat) (a : Station (compile p).source (run (forever p b y) (elapsed p*j))) :
      Station (compile p).source (run (forever p b y) (elapsed p*(j+1))) ∧
      run (forever p b y) (elapsed p*(j+1)) 149=result p (run (forever p b y) (elapsed p*j) 149) := by
    rw [Nat.mul_succ,run_add]
    apply execute p
    rwa [←cycle h]
  have e : Station (compile p).source (run (forever p b y) (elapsed p*i)) := by
    induction i with
    | zero => rw [Nat.mul_zero];exact (ready _ _ _).1
    | succ i ih => exact (step i ih).1
  exact ⟨e,(step i e).2⟩

theorem exterior (h : p≠[]) :
    ∃ (a : Int) (d : Nat), 0<d ∧ ∀ b y j, j<a → forever p b y (j-d)=forever p b y j := by
  let z := forever p false (fun _ => false)
  have u := (ready (compile p).source false (fun _ => false)).1
  have v := (execute p (w:=(compile p).source) (x:=z) (by rwa [←cycle h])).1
  have e : Pulse.eventuallyRepeats z := by
    apply Pulse.half_period (elapsed p) 0 (elapsed p) (149-↑(elapsed p)) (by
      cases p with
      | nil => contradiction
      | cons a p => unfold elapsed duration;omega)
    intro j lo
    have l := u (148-j-elapsed p).toNat
    have r := v (148-j-elapsed p).toNat
    rw [show (148:Int)-↑(148-j-elapsed p).toNat=j+elapsed p by omega] at l r
    rw [origin]
    exact r.trans l.symm
  obtain ⟨a,d,hd,v⟩ := e
  refine ⟨min a 149,d,hd,fun b y j lo => ?_⟩
  have g := v _ (by omega : j<a)
  unfold z forever row at *
  rw [if_pos (by omega),if_pos (by omega)] at g ⊢
  exact g

end Rule30.Rotor.Front.Pair.Compass.Port.Trip
