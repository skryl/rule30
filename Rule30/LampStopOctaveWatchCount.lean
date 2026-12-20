import Rule30.LampStopOctaveWatchCap

/-!
The new value of each unary command is used twice. It sets a speed
for 91 cycles and it supplies the next command's input. Every high
decreases total travel time by 6,188 ticks without altering tape width.
-/
namespace Rule30.LampStop.Octave.Watch
open HiddenFollow.Phase
open Wander (Cmd space time value)
open Lookup (weight cycle repeatBlock gate Flight)
open Grid.Revisit.PhaseCounter.Delay
set_option maxRecDepth 5000

def state : Bool → List Unary.Op → Bool
  | d,[] => d
  | d,a::u => state (a.apply d) u

def tally : Bool → List Unary.Op → Nat
  | _,[] => 0
  | d,a::u => (a.apply d).toNat+tally (a.apply d) u

theorem limit (d : Bool) (u : List Unary.Op) : tally d u≤u.length := by
  induction u generalizing d with
  | nil => exact Nat.le_refl _
  | cons a u ih =>
    have g := ih (a.apply d)
    rw [tally,List.length_cons]
    cases e : a.apply d <;> rw [e] at g <;> simp <;> omega

def task (a : Unary.Op) : List Cmd := .op a::weight 1 true
def tasks : List Unary.Op → List Cmd
  | [] => []
  | a::u => task a++tasks u
def entry (n : Nat) := repeatBlock (gate true) n
def sign (n : Nat) := 2*n
def commands (u : List Unary.Op) := tasks u++(entry (sign u.length)++gate false)
def layout (P : Nat) (u : List Unary.Op) := Shield.guard (P+1)++commands u
def origin (P n : Nat) : Int := 161+612*↑(P+1:Nat)+285889*↑n+3094
def last (P n : Nat) := 514+1776*(P+1)+868016*n+9260
def stamp (P n k : Nat) := last P n-24708*k

theorem repeat_size (v : List Cmd) (n : Nat) : space (repeatBlock v n)=space v*n := by
  induction n with
  | zero => rw [repeatBlock,space,Nat.mul_zero]
  | succ n ih =>
    rw [repeatBlock,(Wander.algebra true _ _).1,ih,Nat.mul_succ,Nat.add_comm]

private theorem spent (n : Nat) (d : Bool)
    (l : (↑(1124214:Nat):Int)-↑n=1*(3094*(92-↑(Lookup.stride d true)))) :
    3742+n+6188*d.toNat=849496 := by
  cases d
  · change (↑(1124214:Nat):Int)-↑n=278460 at l
    change 3742+n+6188*0=849496
    omega
  change (↑(1124214:Nat):Int)-↑n=284648 at l
  change 3742+n+6188*1=849496
  omega

private theorem once (a : Unary.Op) (d : Bool) (w : List Cmd)
    (f : Flight (a.apply d) w (1*(3094*(92-↑(Lookup.stride (a.apply d) true)))) (a.apply d))
    (g : space w=1124214) :
    space (.op a::w)=1129197 ∧ time d (.op a::w)+6188*(a.apply d).toNat=849496 ∧
    value d (.op a::w)=a.apply d := by
  have l := f.distance
  rw [g] at l
  exact ⟨by rw [space,show (Cmd.op a).space=4983 by rfl,g],spent (time (a.apply d) w) (a.apply d) l,f.result⟩

private theorem wsize : space (weight 1 true)=1124214 := by
  rw [weight,repeat_size];rfl

theorem unit (a : Unary.Op) (d : Bool) :
    space (task a)=1129197 ∧ time d (task a)+6188*(a.apply d).toNat=849496 ∧
      value d (task a)=a.apply d := by
  rw [task]
  exact once a d _ (Lookup.weight_flight (a.apply d) true 1) wsize

theorem charges (d : Bool) (u : List Unary.Op) :
    space (tasks u)=1129197*u.length ∧ time d (tasks u)+6188*tally d u=849496*u.length ∧
      value d (tasks u)=state d u := by
  induction u generalizing d with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a u ih =>
    obtain ⟨e,_,g,k,_⟩ := Wander.algebra d (task a) (tasks u)
    obtain ⟨p,q,r⟩ := unit a d
    obtain ⟨b,c,y⟩ := ih (a.apply d)
    rw [tasks,e,k,g,r,p,b,y,state,tally,List.length_cons]
    exact ⟨by omega,by omega,rfl⟩

theorem warm (d : Bool) (P : Nat) :
    space (Shield.guard P)=2388*P ∧ time d (Shield.guard P)=1776*P ∧
      value d (Shield.guard P)=d := by
  have f := Lookup.guard_flight d P
  have s := Shield.guard_width P
  rw [(Wander.sizes _).1] at s
  have e := f.distance
  exact ⟨s,by omega,f.result⟩

theorem account (d : Bool) (P : Nat) (u : List Unary.Op) :
    space (Shield.guard (P+1)++tasks u)=2388*(P+1)+1129197*u.length ∧
    time d (Shield.guard (P+1)++tasks u)+6188*tally d u=1776*(P+1)+849496*u.length ∧
    value d (Shield.guard (P+1)++tasks u)=state d u := by
  obtain ⟨e,_,g,k,_⟩ := Wander.algebra d (Shield.guard (P+1)) (tasks u)
  obtain ⟨l,a,b⟩ := warm d (P+1)
  obtain ⟨p,q,r⟩ := charges d u
  rw [e,k,g,l,a,b,p,r]
  exact ⟨rfl,by omega,rfl⟩

theorem entries (d : Bool) (n : Nat) :
    space (entry n)=12354*n ∧ time d (entry n)=9260*n ∧
      value d (entry n)=(if n=0 then d else true) := by
  induction n generalizing d with
  | zero => exact ⟨rfl,rfl,by simp [entry,repeatBlock,value]⟩
  | succ n ih =>
    obtain ⟨e,_,g,k,_⟩ := Wander.algebra d (gate true) (entry n)
    obtain ⟨a,b,c⟩ := ih true
    have l : entry (n+1)=gate true++entry n := rfl
    rw [l,e,g,k,(Lookup.gate_flight d true).result,a,b,c,
      show space (gate true)=12354 by rfl,show time d (gate true)=9260 by cases d <;> rfl]
    exact ⟨by omega,by omega,by simp⟩

end Rule30.LampStop.Octave.Watch
