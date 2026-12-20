import Rule30.LampStopOctaveMeterCount

/-!
A signed displacement is read without a timer. Five pairs of bare
reads travel 3060 sites. A special last block travels exactly the same
distance, takes 414 extra ticks and reverses the readout polarity.
Every positive register reaches a low mark before this last block.
-/
namespace Rule30.LampStop.Octave.Meter
open HiddenFollow.Phase
open Grid.Revisit.PhaseCounter.Delay
open Wander (Cmd space time value)

def origin (A n : Nat) : Int := 4476-↑A+282761*↑n
def arrival (A B X : Nat) := A+3060*(B-X)
def date (A B n : Nat) := A+500+3060*B+837142*n+3742+8880*(B+n+1)
def last (A B n : Nat) := date A B n+414
def stamp (A B n : Nat) (z : Int) := date A B n-11940*z.toNat

def clear : List Cmd := [.op .zero]
def close : List Cmd := [.bare,.op .zero,.bare,.op .one]
def field (m : Nat) := Shield.guard (5*m)
def fixed (u : List Job) := tasks u++clear
def layout (B : Nat) (u : List Job) :=
  fixed u++(field (B+u.length)++close)
def path (B : Nat) (u : List Job) (z : Int) :=
  fixed u++field (B+u.length+1-z.toNat)

theorem fixed_size (d : Bool) (u : List Job) :
    space (fixed u)=1116843*u.length+4983 ∧
    (↑(time d (fixed u)):Int)+3060*change d u=837142*↑u.length+3742 ∧
    value d (fixed u)=false := by
  obtain ⟨e,_,g,k,_⟩ := Wander.algebra d (tasks u) clear
  obtain ⟨a,b,_⟩ := cost d u
  rw [fixed,e,k,g,a,show time (value d (tasks u)) clear=3742 by rfl]
  exact ⟨rfl,by omega,rfl⟩

theorem count_size (d : Bool) (m : Nat) :
    space (field m)=11940*m ∧ time d (field m)=8880*m ∧ value d (field m)=d := by
  obtain ⟨a,b,c⟩ := Watch.warm d (5*m)
  rw [field,a,b,c]
  exact ⟨by omega,by omega,rfl⟩

theorem full (d : Bool) (B : Nat) (u : List Job) :
    space (layout B u)=1116843*u.length+4983+11940*(B+u.length)+12354 ∧
    (↑(time d (layout B u)):Int)+3060*change d u=
      837142*↑u.length+3742+8880*(↑B+↑u.length)+9294 ∧
    value d (layout B u)=true := by
  obtain ⟨a,_,b,t,_⟩ := Wander.algebra d (fixed u) (field (B+u.length)++close)
  obtain ⟨c,_,e,f,_⟩ := Wander.algebra false (field (B+u.length)) close
  obtain ⟨g,h,r⟩ := fixed_size d u
  obtain ⟨k,l,m⟩ := count_size false (B+u.length)
  rw [layout,a,t,b,g,r,c,e,f,k,l,m,show space close=12354 by rfl,
    show time false close=9294 by rfl]
  exact ⟨by omega,by omega,rfl⟩

theorem alignment (A B : Nat) (u : List Job) :
    origin A u.length-↑(space (layout B u))-1194= -519-↑(last A B u.length) := by
  rw [(full true B u).1]
  unfold origin last date
  omega

theorem finish (A B X : Nat) (u : List Job) (h : X≤B) (e : register X u=0) :
    arrival A B X+500+time true (layout B u)=last A B u.length := by
  have f := (full true B u).2.1
  unfold register at e
  unfold arrival last date
  omega

private theorem pair_add (m n : Nat) : Shield.guard (m+n)=Shield.guard m++Shield.guard n := by
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add,Shield.guard,Shield.guard,ih];rfl

theorem take (B : Nat) (u : List Job) (z : Int) (h : 0<z) :
    ∃v,layout B u=path B u z++v := by
  let m := B+u.length+1-z.toNat
  refine ⟨Shield.guard (5*(B+u.length)-5*m)++close,?_⟩
  rw [layout,path,field,field]
  have e : Shield.guard (5*(B+u.length))=
      Shield.guard (5*m)++Shield.guard (5*(B+u.length)-5*m) :=
    by rw [←pair_add,show 5*m+(5*(B+u.length)-5*m)=5*(B+u.length) by unfold m;omega]
  rw [e]
  simp only [List.append_assoc,m]

theorem run_path (A B X : Nat) (u : List Job) (h : X≤B) (e : 0<register X u) :
    let z := register X u
    let t := stamp A B u.length z
    let v := path B u z
    arrival A B X+500+time true v=t ∧
    origin A u.length-↑(space v)-675+↑t=0 ∧ value true v=false := by
  let z := register X u
  let m := B+u.length+1-z.toNat
  obtain ⟨a,_,b,t,_⟩ := Wander.algebra true (fixed u) (field m)
  obtain ⟨p,q,r⟩ := fixed_size true u
  obtain ⟨s,c,y⟩ := count_size false m
  have g := bound true u
  dsimp only
  rw [path,a,t,b,r,p,s,c,y]
  simp only [m,z,register,stamp,date,arrival,origin] at *
  exact ⟨by omega,by omega,trivial⟩

end Rule30.LampStop.Octave.Meter
