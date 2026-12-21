import Rule30.BobbinRelayRailTwinQuartetTransducer
import Rule30.BobbinRelayRailTwinQuartetSample

/-!
A finite script of arbitrary length on two independent positive input
streams. The generated state and pulse count survive every step, and
the count can be read at every instruction boundary.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Transducer
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 4000

abbrev Script := Nat → Rule
def program (f : Script) (m : Nat) := word (f m)
def body (f : Script) (u v : Tape) (j : Nat) := Line.field (program f) u v 0 j

def state (f : Script) (u v : Tape) (seed : State) : Nat → State
  | 0 => seed
  | m+1 => (f m (u m) (v m) (state f u v seed m)).1

def score (f : Script) (u v : Tape) (seed : State) (m : Nat) :=
  (f m (u m) (v m) (state f u v seed m)).2

def count (f : Script) (u v : Tape) (seed : State) : Nat → Nat
  | 0 => 0
  | m+1 => count f u v seed m+(score f u v seed m).toNat

theorem uniform (f : Script) : Line.Uniform (program f) 640785 479460 :=
  ⟨fun m=>(size (f m)).width,fun m=>(size (f m)).time,fun m=>(size (f m)).phase,by decide⟩

theorem shape (f : Script) (u v : Tape) (j : Nat) :
    Closure.Form (body f u v j) (640785*j) (479460*j) :=
  (uniform f).layout u v 0 j

theorem correct (f : Script) (u v : Tape) (seed : State) (i : Nat) :
    Line.Correct (program f) u v (fun m=>label (state f u v seed m)) (fun m=>i+count f u v seed m) := by
  intro m
  have d := effect (f m) (u m) (v m) (state f u v seed m)
  refine ⟨d.1,?_⟩
  rw [program,d.2,Nat.add_assoc]
  rfl

variable {f : Script} {u v x s : Tape} {n i k j r : Nat} {seed : State}

theorem projection (e : r%15=6) (l : k<j) (a : i<640785) (f : Script) (u v s : Tape) :
    Closure.prepare r (body f u v j s) (640785*k+i)=(Line.pinout (word (f k)) i).read (u k) (v k) :=
  (uniform f).raw e l a u v s

theorem run (h : AtLabel x n i (label seed)) (d : drop x n=body f u v j s) :
    AtLabel (steps x (479460*j)) (n+640785*j) (i+count f u v seed j) (label (state f u v seed j)) ∧
    drop (steps x (479460*j)) (n+640785*j)=s := by
  have z := (uniform f).execute (k:=0) (correct f u v seed i) h d
  rw [Nat.zero_add] at z
  exact z

theorem visit (h : AtLabel x n i (label seed)) (d : drop x n=body f u v j s) (l : k≤j) :
    AtLabel (steps x (479460*k)) (n+640785*k) (i+count f u v seed k) (label (state f u v seed k)) ∧
    drop (steps x (479460*k)) (n+640785*k)=Line.field (program f) u v k (j-k) s :=
  (uniform f).visit (correct f u v seed i) h d l

theorem tally (h : AtLabel x (n+2) i (label seed)) (d : drop x (n+2)=body f u v j s)
    (l : k≤j) (a : r≤i+count f u v seed k) :
    steps x (479460*k+(15*r+10)) (n+640785*k)=(r != i+count f u v seed k) := by
  have q := (visit h d l).1
  rw [show n+2+640785*k=n+640785*k+2 by omega] at q
  rw [steps_add]
  exact Sample.count q a

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Transducer
