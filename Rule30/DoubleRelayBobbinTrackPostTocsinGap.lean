import Rule30.DoubleRelayBobbinTrackPostTocsinPulse

/-! Switching a gate flips a physical short gap to a long gap.
The clock for the next candidate slot comes from the same column. -/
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

def Hit (x : Row) (e : Nat) : Nat → Nat → Prop
  | 0,t => Ring x e t
  | n+1,t => ∃r b s, Fetch x e n r b ∧ Ring (run x r) 0 s ∧ t=r+s

def fire (p : Plan) (b : Bool) (n : Nat) := time p n+point (p n) (state p b n)

variable {x : Row} {v : Bool} {p : Plan} {n t e : Nat}

theorem hit (g : gate x (tape p 0) v) (l : e≤14521) :
    Hit x e n t ↔ t=fire p v n := by
  cases n with
  | zero =>
    rw [Hit,ring (send g) l,fire,time,Nat.zero_add,state]
  | succ n =>
    rw [Hit,fire]
    have a := send (execute g (n+1))
    constructor
    · rintro ⟨r,b,s,h,q,rfl⟩
      obtain ⟨rfl,_⟩ := (fetch g l).mp h
      rw [(ring a (by decide)).mp q]
    rintro rfl
    exact ⟨time p (n+1),state p v n,_,(fetch g l).mpr ⟨rfl,rfl⟩,
      (ring a (by decide)).mpr rfl,rfl⟩

theorem highAt (h : Hit x e n t) : run x t (-884)=true := by
  cases n
  · obtain ⟨_,_,q,_⟩ := h
    exact q
  obtain ⟨_,_,_,_,⟨_,_,q,_⟩,rfl⟩ := h
  rw [run_add]
  exact q

theorem observed (p : Plan) (v : Bool) (l : e≤14521) (n : Nat) :
    Hit (init p v) e n (fire p v n) ∧ run (init p v) (fire p v n) (-884)=true := by
  have h := (hit (n:=n) (first p v) l).mpr rfl
  exact ⟨h,highAt h⟩

theorem live (p : Plan) (v : Bool) (n : Nat) :
    let x := run (init p v) (time p n)
    let d := p n
    (∀t,Hit x 0 0 t ↔ t=point d (x 166)) ∧
    (∀t,Hit (change x) 0 0 t ↔ t=point d (!(x 166))) ∧
    separation (point d (x 166)) (point d (!(x 166)))=34244+17982*d.waits := by
  intro x d
  have g := send (execute (first p v) n)
  have q : x 166=state p v n := site g
  rw [q]
  exact ⟨fun _ => ring g (by decide),fun _ => ring (toggle g) (by decide),apart _ _⟩

private theorem timing (t a b : Nat) :
    (t+(250848+17982*a)+165389=t+(199633+17982*a)+216604) ∧
    (t+(250848+17982*a)+(199633+17982*b)=t+165389+(285092+17982*(a+b))) := by omega

theorem spacing (p : Plan) (v : Bool) (n : Nat) (a : (p n).invert=true) :
    fire p v (n+1)=fire p v n+
      (if run (init p v) (time p n) 166 then
        285092+17982*((p n).waits+(p (n+1)).waits) else 216604) := by
  rw [actual,fire,fire,time,state,a]
  have q := timing (time p n) (p n).waits (p (n+1)).waits
  cases state p v n
  · exact q.1
  exact q.2

theorem alternating (p : Plan) (v : Bool) (n : Nat) (a : (p n).invert=true) :
    let x := run (init p v) (time p n)
    let d := p n
    let d' := p (n+1)
    let wait := fun u : Bool => if u then 285092+17982*(d.waits+d'.waits) else 216604
    ∀t r,Hit x 0 0 t → Hit (change x) 0 0 r →
      Hit x 0 1 (t+wait (x 166)) ∧ Hit (change x) 0 1 (r+wait (!(x 166))) := by
  intro x d d' w t r s z
  have g := input p v n
  have h := toggle g
  have b : x 166=state p v n := site g
  have j : (rest p n 0).invert=true := a
  rw [(hit g (by decide)).mp s,(hit h (by decide)).mp z,b,
    hit g (by decide),hit h (by decide),spacing _ _ 0 j,spacing _ _ 0 j,actual,actual,state,state]
  exact ⟨rfl,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
