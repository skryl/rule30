import Rule30.DoubleRelayBobbinTrackPostTocsinLoop

/-! An observer sees only the ordinary column −884. After
the reply it waits for a physical reset mark and re-arms.
Neither the wait count nor the next update enters the observer. -/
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

def signal (x : Row) (s j : Nat) := run x (s+183773+17982*j) (-884)

def ReadyAt (x : Row) (s j : Nat) :=
  (∀i<j,signal x s i=false) ∧ signal x s j=true

def Read (x : Row) (armed next : Nat) (v : Bool) :=
  ∃s,Cue.Break x armed s ∧ Cue.sample x s 0=v ∧
    ∃j,ReadyAt x s j ∧ next=s+236327+17982*j

inductive Fetch (x : Row) (e : Nat) : Nat → Nat → Bool → Prop
  | start {t b} (h : Read x e t b) : Fetch x e 0 t b
  | more {n t r a b} (h : Fetch x e n t a) (s : Read (run x t) 0 r b) :
      Fetch x e (n+1) (t+r) b

variable {x y : Row} {p : Plan} {b v : Bool} {d : Order} {e n t : Nat}

theorem waited (g : gate x (lay d y) v) (j : Nat) :
    ReadyAt x 14521 j ↔ j=d.waits := by
  have h := release g
  change ((∀i<j,report x i=false) ∧ report x j=true) ↔ _
  constructor
  · intro a
    rcases (show j<d.waits ∨ d.waits<j ∨ j=d.waits by omega) with l|l|l
    · have := a.2.symm.trans (h.1 j l)
      contradiction
    · have := h.2.symm.trans (a.1 d.waits l)
      contradiction
    exact l
  rintro rfl
  exact h

theorem read (g : gate x (lay d y) v) (l : e≤14521) :
    Read x e t b ↔ t=duration d ∧ b=v := by
  have r := detected (y:=order d y) g
  have q : Cue.sample x 14521 0=v := r.2
  constructor
  · rintro ⟨s,h,f,j,w,p⟩
    rw [(Cue.later r.1 l).mp h] at f w p
    rw [(waited g _).mp w] at p
    exact ⟨by unfold duration;omega,f.symm.trans q⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨14521,(Cue.later r.1 l).mpr rfl,q,d.waits,(waited g _).mpr rfl,
    by unfold duration;omega⟩

theorem fetch (g : gate x (tape p 0) v) (l : e≤14521) :
    Fetch x e n t b ↔ t=time p (n+1) ∧ b=state p v n := by
  induction n generalizing t b with
  | zero =>
    constructor
    · intro h
      cases h with
      | start h =>
        have f := (read (send g) l).mp h
        rw [time,time,Nat.zero_add,state]
        exact f
    intro h
    apply Fetch.start
    apply (read (send g) l).mpr
    rwa [time,time,Nat.zero_add,state] at h
  | succ n ih =>
    have a := send (execute g (n+1))
    constructor
    · intro h
      cases h with
      | more h s =>
        obtain ⟨rfl,_⟩ := ih.mp h
        obtain ⟨rfl,c⟩ := (read a (by decide)).mp s
        exact ⟨rfl,c⟩
    rintro ⟨rfl,rfl⟩
    exact Fetch.more (t:=time p (n+1)) (r:=duration (p (n+1))) (a:=state p v n)
      (ih.mpr ⟨rfl,rfl⟩) ((read a (by decide)).mpr ⟨rfl,rfl⟩)

theorem raw (p : Plan) (v : Bool) (l : e≤14521) :
    Fetch (init p v) e n t b ↔
      t=time p (n+1) ∧ b=run (init p v) (time p n) 166 := by
  rw [actual,fetch (first p v) l]

end Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
