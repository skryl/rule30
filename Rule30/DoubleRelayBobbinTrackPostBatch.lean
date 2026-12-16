import Rule30.DoubleRelayBobbinTrackPostInstall

/-! Commit one more generated input at a time. Its aperture is
chosen strictly west of the causal cone of all earlier records.
The number of verified detector intervals grows without bound. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open TrackTriplet (init stream)
set_option Elab.async false

variable {P w : Word} {H : Prop}

structure Batch (P w : Word) where
  board : Board P w
  log : Record
  active : log.valid board.clock P w
  test : log.seen board.x (prior P w log.rank) (stream P w log.rank)
  closed : finite board.x (log.landing+17036)

def commit (h : Latch.Emitter P w H) (a : Board P w) (i n : Nat) : Batch P w where
  board := a.install i h
  log := a.order i n
  active := a.after i n h
  test := a.heard i n h
  closed := a.closed i n h

namespace Batch
variable (b : Batch P w)

def minimum := b.log.rank+b.log.stop+1000

theorem covered : b.log.west≤b.board.clock.tap (3*b.log.rank+1) := by
  have f := b.active.2
  rw [pin,b.active.1] at f
  have g := b.log.before
  have u : 164≤b.log.site := by unfold Record.site here;omega
  unfold Record.west;omega

theorem nextCut {i : Nat} (l : b.minimum≤i) : b.board.clock.tap (3*i+1)<b.log.west := by
  have f := depth b.board.clock (3*i+1)
  rw [show b.board.clock.d=38 from rfl] at f
  unfold minimum at l
  unfold Record.west;omega

theorem next (h : Latch.Emitter P w H) {i : Nat} (l : b.minimum≤i) (n : Nat) :
    b.log.rank<(commit h b.board i n).log.rank ∧
    b.log.stop<(commit h b.board i n).log.date ∧
    ∀j≥b.log.west,b.board.x j=(commit h b.board i n).board.x j := by
  have r := b.nextCut l
  have u := roomy b.board.clock h rfl i
  rw [pin] at u
  refine ⟨show b.log.rank<i by unfold minimum at l;omega,
    show b.log.stop<tick b.board.clock P w i by unfold Record.west at r;omega,?_⟩
  intro j g
  exact (b.board.preserve i h j (by omega)).symm

theorem validOn (h : Latch.Emitter P w H) {c : Clock}
    (p : c.P=b.board.clock.P) (d : c.d=38)
    (a : ∀j≥b.log.west,b.board.x j=c.x j) : b.log.valid c P w := by
  have t := b.covered
  obtain ⟨q,r⟩ := same b.board.clock h p.symm (show b.board.clock.d=c.d from d.symm)
    b.log.rank (fun j l=>a j (by omega))
  exact ⟨q.symm.trans b.active.1,r.symm.trans b.active.2⟩

end Batch

/-- The calendar uses lengths only. Each selected rank takes a
different candidate phase, cycling through all forty. -/
def align (n lo : Nat) := lo+20+(n+40-(lo+20)%40)%40

theorem aligned (n lo : Nat) :
    lo+20≤align n lo ∧ align n lo≤lo+59 ∧ (align n lo)%40=n%40 := by
  unfold align
  omega

def calendar (p m : Nat) : Nat → Nat
  | 0 => align 0 (8*m)
  | n+1 =>
    let i := calendar p m n
    align (n+1) (i+Cost.endAt p m i n+1000)

theorem separated (p m n : Nat) :
    let i := calendar p m n
    i+Cost.endAt p m i n+1000≤calendar p m (n+1) := by
  rw [calendar]
  exact Nat.le_trans (Nat.le_add_right _ 20) (aligned _ _).1

theorem position (p m n : Nat) :
    8*m+20+n≤calendar p m n ∧ calendar p m n%40=n%40 := by
  induction n with
  | zero => exact ⟨(aligned _ _).1,(aligned _ _).2.2⟩
  | succ n ih =>
    have a := separated p m n
    dsimp only at a
    exact ⟨by omega,(aligned _ _).2.2⟩

variable (h : Latch.Emitter P w H)

def batch : Nat → Batch P w
  | 0 => commit h (initial P w) (calendar P.length w.length 0) 0
  | n+1 => commit h (batch n).board (calendar P.length w.length (n+1)) (n+1)

def log (n : Nat) := (batch h n).log
def part (n : Nat) := (batch h n).board

theorem times (n : Nat) :
    (part h n).E=(log h n).landing ∧ (part h n).R=17036 := by cases n <;> exact ⟨rfl,rfl⟩

theorem count (n : Nat) : (log h n).copies=n := by cases n <;> rfl

theorem plan (n : Nat) : (log h n).rank=calendar P.length w.length n := by cases n <;> rfl

theorem rank (n : Nat) : (init w).length+20+n≤(log h n).rank := by
  rw [plan,init,Weave.length]
  exact (position P.length w.length n).1

theorem budget (n : Nat) :
    (log h n).stop≤Cost.endAt P.length w.length (calendar P.length w.length n) n := by
  induction n with
  | zero => exact (initial P w).cost _ _ h (Nat.zero_le _) rfl
  | succ n ih =>
    have a := separated P.length w.length n
    dsimp only at a
    have f := (log h n).before
    have e := times h n
    exact (part h n).cost (calendar P.length w.length (n+1)) (n+1) h (by omega) e.2

theorem later (n : Nat) :
    (log h n).rank<(log h (n+1)).rank ∧
    (log h n).stop<(log h (n+1)).date ∧
    ∀j≥(log h n).west,(part h n).x j=(part h (n+1)).x j := by
  have r : (batch h n).minimum≤calendar P.length w.length (n+1) := by
    change (log h n).rank+(log h n).stop+1000≤_
    have a := separated P.length w.length n
    dsimp only at a
    rw [plan]
    have := budget h n
    omega
  exact (batch h n).next h r (n+1)

theorem length (n : Nat) : n≤(log h n).stop := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := (later h n).2.1
    have := (log h (n+1)).before
    omega

theorem frozen {n m : Nat} (a : n≤m) :
    (log h m).west≤(log h n).west ∧
    ∀j≥(log h n).west,(part h n).x j=(part h m).x j := by
  induction a with
  | refl => exact ⟨Int.le_refl _,fun _ _=>rfl⟩
  | @step k _ ih =>
    have g := later h k
    constructor
    · have r := (log h (k+1)).before
      have p := ih.1
      change (log h (k+1)).west≤(log h n).west
      unfold Record.west at p ⊢;omega
    intro j l
    exact (ih.2 j l).trans (g.2.2 j (Int.le_trans ih.1 l))

theorem reports (m : Nat) :
    finite (part h m).x ((log h m).landing+17036) ∧
    ∀n≤m,(log h n).valid (part h m).clock P w ∧
      (log h n).seen (part h m).x (prior P w (log h n).rank) (stream P w (log h n).rank) := by
  refine ⟨(batch h m).closed,?_⟩
  intro n l
  have a := (frozen h l).2
  exact ⟨(batch h n).validOn h rfl rfl a,(log h n).survives a (batch h n).test⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume
