import Rule30.DoubleRelayBobbinTrackPostTocsinGap

/-! Prescribe an arbitrary sequence of long gaps. Short gaps have
one constant length. The initial gate picks the order in every pair. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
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

def agenda (f : Nat → Nat) : Plan := fun i =>
  ⟨if i%2=1 then f (i/2) else 0,true⟩

def wide (n : Nat) := 285092+17982*n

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
    fire p v (2*n+1)=fire p v (2*n)+(if v then wide (f n) else 216604) ∧
    fire p v (2*n+2)=fire p v (2*n+1)+(if v then 216604 else wide (f n)) := by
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

theorem programmed (f : Nat → Nat) (v : Bool) {e : Nat} (l : e≤14521) (n : Nat) :
    let x := init (agenda f) v
    let g := if v then wide (f n) else 216604
    let h := if v then 216604 else wide (f n)
    ∃t,Hit x e (2*n) t ∧ Hit x e (2*n+1) (t+g) ∧ Hit x e (2*n+2) (t+g+h) := by
  intro x g h
  have a := pulseTrain f v n
  have r := (observed (agenda f) v l (2*n+1)).1
  have s := (observed (agenda f) v l (2*n+2)).1
  rw [a.2,a.1] at s
  rw [a.1] at r
  exact ⟨_,(observed (agenda f) v l (2*n)).1,r,s⟩

theorem unbounded {e : Nat} (l : e≤14521) (n bound : Nat) :
    let x := init (agenda id) false
    ∃m≥n,∃t r, Hit x e (2*m) t ∧ Hit x e (2*m+1) (t+216604) ∧
      Hit x e (2*m+2) r ∧ t+216604+bound<r := by
  intro x
  obtain ⟨t,a,b,c⟩ := programmed id false l (n+bound)
  exact ⟨n+bound,by omega,t,t+216604+wide (n+bound),a,b,c,by unfold wide;omega⟩

theorem finiteAgenda {m n : Nat} {f : Nat → Nat} (l : m<n)
    (h : ∀j,f (m+j)=f (n+j)) :
    ∃E : Encoding,∀w : List Bool,E.row w=init (agenda f) (w.headD false) := by
  apply common (m:=2*m) (n:=2*n) (by omega)
  funext j
  rw [rest,rest,agenda,agenda,show (2*m+j)%2=(2*n+j)%2 by omega,
    show (2*m+j)/2=m+j/2 by omega, show (2*n+j)/2=n+j/2 by omega,h]

end Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
