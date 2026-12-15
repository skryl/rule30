import Rule30.WatchHeadCanalNeedleResult

/-! A direct write of 0110. At the end of the write, the four
actual data taps carry 0,1,1,0 in that order. All experiments use
the same physical row through tick 169. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
open Compass.Pulse (Word)

def flag : Word := [false,true,true,false]
def program : CTS.Program := ⟨4,by decide,fun i => if i.val=0 then flag else []⟩
def target : Plan.Target :=
  ⟨program,⟨0,by change 0<4;decide⟩,4,by decide,by
    intro i
    change (if i.val=0 then flag else ([] : Word)).length≤4
    split <;> decide⟩

def seed (a : Bool) := 0x1ae8786329c ^^^ (a.toNat<<<32)
def board (n : Nat) (a : Bool) := lay (site n) 0 (seed a)
def stamp (n : Nat) := 1168+129*n
def cap : Nat := 0x6b0e9e143afaa87ccc7c76d4b0ef2015f4b38aa2801055a2157e6
def pairCap : Nat := 0x6b6b956e6128a8e9aff40eb844bdfa0bb246fb0ce9aa3d9ec4a5829c

variable (n : Nat)

theorem initial :
    board n true (site n+33)=true ∧ board n false (site n+33)=false ∧
    flip (board n true) (site n+33)=board n false := by
  unfold board
  rw [show site n+33=site n+1+↑(32:Nat) by omega,upper,upper,complement]
  exact ⟨by decide +kernel,by decide +kernel,by
    rw [show seed true ^^^2^32=seed false by decide +kernel]⟩

private def check (z : Nat) (_ t : Nat) := t==z

private theorem certificate {k z : Nat} (h : inspect (check z) k 0 (seed true)=true) :
    trace (board n true) (site n) 0 k ∧ run (board n true) k=lay (site n) k z := by
  obtain ⟨a,y,e,r⟩ := inspected h (site n)
  rw [check,beq_iff_eq] at e
  rw [e,Nat.zero_add] at r
  exact ⟨a,r⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false

theorem field :
    trace (board n true) (site n) 0 170 ∧ run (board n true) 170=lay (site n) 170 cap :=
  certificate _ (by decide +kernel)

theorem pairField :
    trace (board n true) (site n) 0 182 ∧ run (board n true) 182=lay (site n) 182 pairCap :=
  certificate _ (by decide +kernel)

def pins (x : Row) :=
  (x (site n+201),x (site n+200),x (site n+198),x (site n+195))

abbrev Input := Bool × Bool × Bool × Bool
def key : Input := (false,true,true,false)

theorem written : pins n (run (board n true) 170)=key := by
  rw [pins,(field n).2,show site n+201=site n+1+↑(200:Nat) by omega,upper,
    show site n+200=site n+1+↑(199:Nat) by omega,upper,
    show site n+198=site n+1+↑(197:Nat) by omega,upper,
    show site n+195=site n+1+↑(194:Nat) by omega,upper]
  decide +kernel

theorem front :
    run (board n true) 182 (site n+212)=true ∧ run (board n true) 182 (site n+210)=true := by
  rw [(pairField n).2,show site n+212=site n+1+↑(211:Nat) by omega,upper,
    show site n+210=site n+1+↑(209:Nat) by omega,upper]
  decide +kernel

theorem packet :
    trace (board n true) (site n) 0 1168 ∧ Pulse (run (board n true) 1168) (site n) :=
  signal (by decide +kernel) _

theorem first : Watched.Control.First (board n true) (stamp n) :=
  fires (deliver (packet n).1 (packet n).2 n).1

theorem negative : Off (board n false) (site n) :=
  silent (k:=130) (by decide +kernel) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
