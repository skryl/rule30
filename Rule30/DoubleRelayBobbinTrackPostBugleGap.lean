import Rule30.DoubleRelayBobbinTrackPostBugleDetector

/-! Genuine adjacent matches of a fixed word. The live input
chooses whether the short or the long interval comes first. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (found)

def Next (dense : Bool) (x : Row) (a b : Nat) :=
  found true dense x a ∧ found true dense x b ∧ a<b ∧
    ∀t,a<t → t<b → ¬found true dense x t

variable {x : Row} {p : Plan} {v : Bool} {n : Nat}

theorem adjacent (g : gate x (tape p 0) v) (dense : Bool)
    (a : admits (p n) (state p v n)=true) (b : admits (p (n+1)) (state p v (n+1))=true) :
    Next dense x (fire p v n) (fire p v (n+1)) := by
  refine ⟨(detect g _ _).mpr ⟨n,a,rfl⟩,(detect g _ _).mpr ⟨n+1,b,rfl⟩,
    strict p v n,?_⟩
  intro t l u h
  by_cases r : t<time p (n+1)
  · have z := ((window g dense n (by unfold fire at l;omega) r).mp h).2
    omega
  have z : t<time p (n+1+1) := by
    have := inside (p (n+1)) (state p v (n+1))
    rw [time]
    unfold fire at u
    omega
  have := ((window g dense (n+1) (by omega) z).mp h).2
  omega

private theorem timing (t a b : Nat) :
    (t+(138628+17982*a)+53183=t+(87427+17982*a)+104384) ∧
    (t+(138628+17982*a)+(87427+17982*b)=t+53183+(172872+17982*(a+b))) := by omega

theorem spacing (p : Plan) (v : Bool) (n : Nat) (a : (p n).invert=true) :
    fire p v (n+1)=fire p v n+
      (if run (init p v) (time p n) 164 then
        172872+17982*((p n).waits+(p (n+1)).waits) else 104384) := by
  rw [actual,fire,fire,time,state,a]
  have q := timing (time p n) (p n).waits (p (n+1)).waits
  cases state p v n
  · exact q.1
  exact q.2

def agenda (f : Nat → Nat) : Plan := fun i =>
  ⟨if i%2=1 then f (i/2) else 0,true,true,true⟩

def wide (n : Nat) := 172872+17982*n

theorem even (f : Nat → Nat) (v : Bool) (n : Nat) : state (agenda f) v (2*n)=v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,state,state,ih]
    cases v <;> rfl

theorem odd (f : Nat → Nat) (v : Bool) (n : Nat) :
    state (agenda f) v (2*n+1)= !v := by
  rw [state,even]
  cases v <;> rfl

theorem pulseTrain (f : Nat → Nat) (v : Bool) (n : Nat) :
    let p := agenda f
    fire p v (2*n+1)=fire p v (2*n)+(if v then wide (f n) else 104384) ∧
    fire p v (2*n+2)=fire p v (2*n+1)+(if v then 104384 else wide (f n)) := by
  intro p
  have a : (p (2*n)).waits=0 := by
    rw [show p=agenda f by rfl,agenda,if_neg (by omega)]
  have b : (p (2*n+1)).waits=f n := by
    rw [show p=agenda f by rfl,agenda,if_pos (by omega),
      show (2*n+1)/2=n by omega]
  have c : (p (2*n+2)).waits=0 := by
    rw [show p=agenda f by rfl,agenda,if_neg (by omega)]
  have w : state p v (2*n)=v := even f v n
  have z : state p v (2*n+1)= !v := odd f v n
  constructor
  · rw [spacing p v (2*n) rfl,actual,w,a,b,Nat.zero_add]
    rfl
  rw [spacing p v (2*n+1) rfl,actual,z,b,c,Nat.add_zero]
  cases v <;> rfl

theorem both (f : Nat → Nat) (n : Nat) (v : Bool) :
    admits (agenda f n) v=true := by cases v <;> rfl

theorem programmed (f : Nat → Nat) (v dense : Bool) (n : Nat) :
    let x := init (agenda f) v
    let g := if v then wide (f n) else 104384
    let h := if v then 104384 else wide (f n)
    ∃t,Next dense x t (t+g) ∧ Next dense x (t+g) (t+g+h) := by
  intro x g h
  have a := pulseTrain f v n
  have z := first (agenda f) v
  have r := adjacent z dense (n:=2*n) (both _ _ _) (both _ _ _)
  have s := adjacent z dense (n:=2*n+1) (both _ _ _) (both _ _ _)
  rw [a.2,a.1] at s
  rw [a.1] at r
  exact ⟨_,r,s⟩

theorem unbounded (dense : Bool) (bound : Nat) :
    let x := init (agenda id) false
    ∃t r, Next dense x t (t+104384) ∧ Next dense x (t+104384) r ∧ t+104384+bound<r := by
  intro x
  obtain ⟨t,a,b⟩ := programmed id false dense bound
  exact ⟨t,t+104384+wide bound,a,b,by unfold wide;omega⟩

theorem finiteAgenda {m n : Nat} {f : Nat → Nat} (l : m<n)
    (h : ∀j,f (m+j)=f (n+j)) :
    ∃E : Encoding,∀w : List Bool,E.row w=init (agenda f) (w.headD false) := by
  apply common (m:=2*m) (n:=2*n) (by omega)
  funext j
  rw [rest,rest,agenda,agenda,show (2*m+j)%2=(2*n+j)%2 by omega,
    show (2*m+j)/2=m+j/2 by omega, show (2*n+j)/2=n+j/2 by omega,h]

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
