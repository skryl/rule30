import Rule30.LampStopOctaveMeter

/-!
A signed counter with a one-bit controller. Each command updates
the controller, then optionally charges +1 or −1 using the new bit.
No saturation is applied. The charge is 3060 ticks of travel time,
equal to five literal Latch positions.
-/
namespace Rule30.LampStop.Octave.Meter
open HiddenFollow.Phase
open Wander (Cmd space time value)
open Lookup (Flight cycle repeatBlock)

structure Job where
  act : Unary.Op
  count : Bool

def Job.amount (a : Job) (b : Bool) : Int :=
  if a.count then if b then 1 else -1 else 0
def Job.effect (a : Job) (d : Bool) := a.amount (a.act.apply d)

def state : Bool → List Job → Bool
  | d,[] => d
  | d,a::u => state (a.act.apply d) u
def change : Bool → List Job → Int
  | _,[] => 0
  | d,a::u => a.effect d+change (a.act.apply d) u
def register (x : Int) (u : List Job) := x+change true u

theorem bound (d : Bool) (u : List Job) :
    - (↑u.length:Int)≤change d u ∧ change d u≤↑u.length := by
  induction u generalizing d with
  | nil => simp [change]
  | cons a u ih =>
    have f := ih (a.act.apply d)
    have e : -1≤a.effect d ∧ a.effect d≤1 := by
      unfold Job.effect Job.amount
      split <;> first | decide | (split <;> decide)
    rw [change,List.length_cons]
    omega

theorem join (d : Bool) (u v : List Job) :
    state d (u++v)=state (state d u) v ∧
    change d (u++v)=change d u+change (state d u) v := by
  induction u generalizing d with
  | nil => simp [state,change]
  | cons a u ih =>
    obtain ⟨e,f⟩ := ih (a.act.apply d)
    rw [List.cons_append,state,change,e,f,change,state,Int.add_assoc]
    exact ⟨rfl,rfl⟩

theorem update (x : Int) (u : List Job) (a : Job) :
    register x (u++[a])=register x u+a.amount (state true (u++[a])) := by
  rw [register,register,(join true u [a]).1,(join true u [a]).2,change,change,state,state,
    Job.effect,Int.add_zero,Int.add_assoc]

def rail (b : Bool) := repeatBlock (cycle b) 90
def task (a : Job) := Cmd.op a.act::rail a.count
def tasks : List Job → List Cmd
  | [] => []
  | a::u => task a++tasks u

theorem rail_width (b : Bool) : space (rail b)=1111860 := by
  rw [rail,Watch.repeat_size,show space (cycle b)=12354 by cases b <;> rfl]

private theorem rail_charge (a : Job) (b : Bool) :
    Flight b (rail a.count) (278460+3060*a.amount b) b := by
  apply ((Lookup.cycle_flight b a.count).repeat 90).move
  unfold Job.amount
  cases a.count <;> cases b <;> decide

private theorem unit_aux (a : Job) (d : Bool) (w : List Cmd)
    (f : Flight (a.act.apply d) w (278460+3060*a.effect d) (a.act.apply d))
    (s : space w=1111860) :
    space (.op a.act::w)=1116843 ∧
    (↑(time d (.op a.act::w)):Int)+3060*a.effect d=837142 ∧
    value d (.op a.act::w)=a.act.apply d := by
  have l := f.distance
  rw [s] at l
  refine ⟨by rw [space,show (Cmd.op a.act).space=4983 by rfl,s],?_,f.result⟩
  rw [time,show (Cmd.op a.act).ticks d=3742 by rfl,show (Cmd.op a.act).apply d=a.act.apply d by rfl]
  omega

theorem unit (a : Job) (d : Bool) :
    space (task a)=1116843 ∧ (↑(time d (task a)):Int)+3060*a.effect d=837142 ∧
    value d (task a)=a.act.apply d := by
  rw [task]
  exact unit_aux a d _ (rail_charge a (a.act.apply d)) (rail_width _)

theorem cost (d : Bool) (u : List Job) :
    space (tasks u)=1116843*u.length ∧
    (↑(time d (tasks u)):Int)+3060*change d u=837142*↑u.length ∧
    value d (tasks u)=state d u := by
  induction u generalizing d with
  | nil => simp [tasks,space,time,value,change,state]
  | cons a u ih =>
    obtain ⟨e,_,g,s,_⟩ := Wander.algebra d (task a) (tasks u)
    obtain ⟨p,q,r⟩ := unit a d
    obtain ⟨b,c,y⟩ := ih (a.act.apply d)
    rw [tasks,e,g,s,r,p,b,y,state,change,List.length_cons]
    exact ⟨by omega,by omega,rfl⟩

theorem tasks_add (u v : List Job) : tasks (u++v)=tasks u++tasks v := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,tasks,tasks,ih,List.append_assoc]

end Rule30.LampStop.Octave.Meter
