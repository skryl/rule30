import Rule30.BobbinLogicReturnBanks
import Rule30.ForwardLoomBobbinScaleProgram

/-! Constant paths for writes and exits. Each branch, write or
clear operation now uses fifty sweeps of the same five appendants. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
open Drift (Sends convert)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def still := List.replicate 50 (0 : Digit)
def grow := 4 :: ((Scale.route .push).dropLast ++ List.replicate 14 0)
def clear := 4 :: (Scale.erase ++ List.replicate 12 0)
def finalPhase (p : Digit) := List.replicate 49 (0 : Digit) ++ [p]

theorem copies {s : Tape} {k : Nat}
    (h : Sends s [0] s (ticks 0 k)) (x : Nat) :
    Sends s (ticks 0 x) s (ticks 0 (k*x)) := by
  rw [ticks,ticks,Action.rep.mul]
  exact Scale.copies h x

theorem times (x : Nat) : Sends grow (ticks 0 x) grow (ticks 0 (5*x)) := by
  apply copies
  apply Reel.sound
  decide +kernel

theorem keep (x : Nat) : Sends still (ticks 0 x) still (ticks 0 x) := by
  apply Reel.copies
  apply Reel.sound
  decide +kernel

theorem empty (x : Nat) : Sends clear (ticks 0 x) clear [] := by
  have h : Sends clear [0] clear (ticks 0 0) := by apply Reel.sound; decide +kernel
  have q := copies h x
  rw [Nat.zero_mul] at q
  exact q

theorem loop {u v : Tape} {p : Digit}
    (h : Sends still u (finalPhase p) v) :
    turns ⟨0,u⟩ 50=⟨p,v⟩ := by
  have r := Scale.closes (p:=0) (q:=p) (i:=still) (a:=u)
    (by rw [h.1];rfl)
  rw [h.2] at r
  exact r

def putLeft (b : Bool) (a : Banks) : Banks :=
  ⟨convert still grow a.front, convert grow still (ticks 0 b.toNat++a.center),
   convert still still a.back⟩

def putRight (b : Bool) (a : Banks) : Banks :=
  ⟨convert still still a.front, convert still grow a.center,
   convert grow still (ticks 0 b.toNat++a.back)⟩

def finish (s : State) : Banks :=
  ⟨convert still clear [], convert clear clear [], convert clear (finalPhase s.write) s.ones⟩

theorem writeLeft (b : Bool) (a : Banks) (x y : Nat) :
    turns (run (putLeft b a) x y) 50=run a (5*x+b.toNat) y := by
  have f := (Drift.realizes still grow a.front rfl).join (times x)
  have g := (f.join (Drift.realizes grow still (ticks 0 b.toNat++a.center) rfl)).join (keep y)
  have h := g.join (Drift.realizes still still a.back rfl)
  rw [List.append_assoc a.front,←List.append_assoc (ticks 0 (5*x)),←Reel.ticks_add,
    ←List.append_assoc] at h
  exact loop (p:=0) h

theorem writeRight (b : Bool) (a : Banks) (x y : Nat) :
    turns (run (putRight b a) x y) 50=run a x (5*y+b.toNat) := by
  have f := (Drift.realizes still still a.front rfl).join (keep x)
  have g := (f.join (Drift.realizes still grow a.center rfl)).join (times y)
  have h := g.join (Drift.realizes grow still (ticks 0 b.toNat++a.back) rfl)
  rw [List.append_assoc (a.front++ticks 0 x++a.center),←List.append_assoc (ticks 0 (5*y)),
    ←Reel.ticks_add,←List.append_assoc] at h
  exact loop (p:=0) h

theorem exit (s : State) (x y : Nat) :
    turns (run (finish s) x y) 50=s := by
  have f := (Drift.realizes still clear [] rfl).join (empty x)
  have g := (f.join (Drift.realizes clear clear [] rfl)).join (empty y)
  have h := g.join (Drift.realizes clear (finalPhase s.write) s.ones rfl)
  exact loop h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
