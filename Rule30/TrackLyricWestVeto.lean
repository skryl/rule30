import Rule30.TrackLyricWestIntervals
import Rule30.TrackLyricWestDigits

/-! A single Boolean pulse at the start of each productive write, after
the initial growth, is enough. The receiver derives the phase and the
number of octal epochs to skip from that timestamp. It needs neither
the end of the write nor any observation of zero-head commands.
This file does not realize the pulses on the unedited row. -/
namespace Rule30.TrackLyric.West.Empty
open HiddenTile.Ivy.Fifo (Word table)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 1000

def mark (p : CTS.Program) (w : Word) (s : Nat) :=
  3<s/period p ∧ ∃k,opening p w k s ∧ line p w k≠[] ∧ writing p w k

def due (p : CTS.Program) (s : Nat) :=
  width (s/period p)+(table p (Digits.index p s)).length

def ready (p : CTS.Program) (signal : Nat → Prop) (t : Nat) :=
  (∃s,s≤t ∧ signal s) ∧ ∀s,s≤t → signal s → due p s≤width (t/period p)

def listen (p : CTS.Program) (signal : Nat → Prop) (x : Row) :=
  ∃t,ready p signal t ∧ observe p x t=true

variable {p : CTS.Program} {w : Word} {j k s t u : Nat}

theorem earlier (d : j≤k) : tailAt p w j≤tailAt p w k := by
  induction d with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (lengthNext ..)

theorem beforeEnd (a : line p w j≠[]) (h : line p w k=[]) : j<k := by
  apply Nat.lt_of_not_ge
  intro r
  apply a
  clear a
  induction r with
  | refl => exact h
  | step _ ih =>
    change HiddenTile.Ivy.Fifo.line p w _=[]
    rw [HiddenTile.Ivy.Fifo.tick]
    exact show HiddenTile.Ivy.Fifo.takeOne _ _=[] from by
      change HiddenTile.Ivy.Fifo.line p w _=[] at ih
      rw [ih];rfl

theorem charge (h : line p w k≠[]) (r : writing p w k) :
    tailAt p w k+(table p k).length=tailAt p w (k+1) := by
  change HiddenTile.Ivy.Fifo.line p w k≠[] at h
  change k+(HiddenTile.Ivy.Fifo.line p w k).length<
    k+1+(HiddenTile.Ivy.Fifo.line p w (k+1)).length at r
  change k+(HiddenTile.Ivy.Fifo.line p w k).length+_=
    k+1+(HiddenTile.Ivy.Fifo.line p w (k+1)).length
  rw [HiddenTile.Ivy.Fifo.tick] at r ⊢
  cases z : HiddenTile.Ivy.Fifo.line p w k with
  | nil => exact False.elim (h z)
  | cons b v =>
    rw [z] at r
    cases b <;> simp [HiddenTile.Ivy.Fifo.takeOne] at r ⊢ <;> omega

theorem encoded (g : produces p) (l : liveStart w) (a : opening p w k s)
    (d : 3<s/period p) (h : line p w k≠[]) (r : writing p w k) :
    due p s=tailAt p w (k+1) := by
  have nz : w≠[] := by obtain ⟨v,rfl|rfl⟩ := l <;> simp
  have ex : expanded p w k := (initial g l a).resolve_left (fun y => Nat.not_le.mpr d y.1)
  rw [due,Digits.command a,(genuine a ex nz).1]
  exact charge h r

theorem allowed (g : produces p) (l : liveStart w)
    (a : opening p w k t) (h : line p w k=[]) (seed : ∃s,mark p w s) :
    ready p (mark p w) t := by
  have nz : w≠[] := by obtain ⟨v,rfl|rfl⟩ := l <;> simp
  have ex : expanded p w k := (initial g l a).resolve_left (fun y => y.2 h)
  constructor
  · obtain ⟨s,d,j,b,i,r⟩ := seed
    exact ⟨s,sorted b a (Nat.le_of_lt (beforeEnd i h)),d,j,b,i,r⟩
  rintro s _ ⟨d,j,b,i,r⟩
  rw [encoded g l b d i r,(genuine a ex nz).1]
  exact earlier (beforeEnd i h)

theorem veto (g : produces p) (l : liveStart w)
    (no : ¬Halts CTS.next CTS.halted (CTS.initial p w))
    (h : observe p ((Queue.code p).row w) t=true) :
    ¬ready p (mark p w) t := by
  rintro ⟨⟨v,y,d,j,z,_,_⟩,ok⟩
  obtain ⟨k,s,u,a,b,c,e,r⟩ := fault g l no h
  have jle : j≤k := by
    apply Nat.le_of_not_gt
    intro n
    have := sorted b z n
    omega
  have f : 3<s/period p := Nat.lt_of_lt_of_le d (divOrder (sorted z a jle))
  have i : line p w k≠[] := fun v => no ⟨k,v⟩
  have n := ok s (Nat.le_of_lt c) ⟨f,k,a,i,r⟩
  rw [encoded g l a f i r] at n
  have v : edgeAge p (tailAt p w (k+1))≤edgeAge p (width (t/period p)) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<8) n)) _
  have := limit b
  have := (passed h).2
  omega

theorem listens (g : produces p) (l : liveStart w) (seed : ∃s,mark p w s) :
    listen p (mark p w) ((Queue.code p).row w) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,a,h⟩
    exact Classical.byContradiction fun no => veto g l no h a
  intro y
  obtain ⟨t,⟨k,o⟩,h⟩ := (faithful g l).mpr y
  exact ⟨t,allowed g l o ((command g l o).mp h) seed,h⟩

end Rule30.TrackLyric.West.Empty
