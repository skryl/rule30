import Rule30.BobbinRelayRailTwentyThreeParallelFieldFenceAlarm

/-!
Exclude any earlier crossing, including within the command
that spends the first absent pulse. A strict prefix of the last
tile is enough. In the three-input case the next two tiles matter.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Fence
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k t r l m h : Nat} {u v z : Trace} {w p : List Bool} {a b c : Bool}

theorem beforeGuard : Guard (total 1) (register true) before 13 (-204) := by
  have h := (guard (q:=-204) Link.e15 (by decide +kernel)).follow
    ((guard (q:=-306) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-408) Link.e0 (by decide +kernel)).follow
    ((guard (q:=-30) Link.e54 (by decide +kernel)).follow
    ((guard (q:=30) Link.e54 (by decide +kernel)).follow
    ((guard (q:=90) Link.e54 (by decide +kernel)).follow
    ((guard (q:=150) Link.e23 (by decide +kernel)).follow
    ((guard (q:=48) Link.e45 (by decide +kernel)).follow
    ((guard (q:=108) Link.e45 (by decide +kernel)).follow
    ((guard (q:=168) Link.e46 (by decide +kernel)).follow
    ((guard (q:=228) Link.e10 (by decide +kernel)).follow
    ((guard (q:=126) Link.e35 (by decide +kernel)).follow
    ((guard (q:=24) Link.e2 (by decide +kernel)).follow
    ((guard (q:=402) Link.e94 (by decide +kernel)).follow
    ((guard (q:=462) Link.e94 (by decide +kernel))))))))))))))))
  exact h

theorem longGuard : Guard (total 3) (register true) (tail .down) 15 (-204) := by
  have h := (guard (q:=-204) Link.e25 (by decide +kernel)).follow
    ((guard (q:=-306) Link.e14 (by decide +kernel)).follow
    ((guard (q:=-408) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-510) Link.e42 (by decide +kernel)).follow
    ((guard (q:=-450) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-390) Link.e44 (by decide +kernel)).follow
    ((guard (q:=-330) Link.e5 (by decide +kernel)).follow
    ((guard (q:=48) Link.e55 (by decide +kernel)).follow
    ((guard (q:=108) Link.e55 (by decide +kernel)).follow
    ((guard (q:=168) Link.e55 (by decide +kernel)).follow
    ((guard (q:=228) Link.e24 (by decide +kernel)).follow
    ((guard (q:=126) Link.e14 (by decide +kernel)).follow
    ((guard (q:=24) Link.e35 (by decide +kernel)).follow
    ((guard (q:=-78) Link.e42 (by decide +kernel)).follow
    ((guard (q:=-18) Link.e44 (by decide +kernel)).follow
    ((guard (q:=42) Link.e44 (by decide +kernel)).follow
    ((guard (q:=102) Link.e6 (by decide +kernel))))))))))))))))))
  exact h

theorem inputs (c a b : Bool) :
    Guard (register c) (total (c.toNat+a.toNat+b.toNat)) (first a++second b) 29 0 :=
  Guard.follow (firstGuard c a) (secondGuard c a b |>.allow (by
    rw [(spans a b).1];decide))

theorem short (hn : 2≤n) (d : Distance x n h) (g : Mark (steps x (12*h)) n (register c))
    (y : drop x n=prefixTape (command a b .down) s) (l : Stable s)
    (o : credit n h≤0) (z : c.toNat+a.toNat+b.toNat=1) :
    Quiet x n 778 := by
  have p := inputs c a b
  rw [z] at p
  have e := p.follow (beforeGuard.allow (by rw [along,(spans a b).1,(spans a b).2.1];decide))
  rw [command,splitDebit,←List.append_assoc,loadAppend] at y
  have len : width ((first a++second b)++before)=766 := by
    rw [along,along,location,(spans a b).1,(spans a b).2.1]
  have r := e.quiet hn d g y (prepend _ l) o
  have f := endStock y
  obtain ⟨u,m⟩ := move e.works hn d g y (prepend _ l)
  rw [len] at r f u m
  change drop x (n+766)=prefixTape [true] (prefixTape [false] s) at f
  have a : covered (register true) true 522 12=true := by decide +kernel
  exact adjacent r (partialTile a (by decide) u m f (prepend _ l)
    (by unfold credit at *;omega))

theorem over (hn : 2≤n) (d : Distance x n h) (g : Mark (steps x (12*h)) n (register true))
    (y : drop x n=prefixTape [false,false] s) (l : Stable s)
    (o : credit n h≤480) : Quiet x n 18 := by
  have f : Guard (register true) (register false) [false] 1 480 :=
    guard Link.e26 (by decide +kernel)
  change drop x n=prefixTape [false] (prefixTape [false] s) at y
  have r := f.quiet hn d g y (prepend _ l) o
  obtain ⟨u,m⟩ := move f.works hn d g y (prepend _ l)
  have a : covered (register false) false 378 4=true := by decide +kernel
  exact adjacent r (partialTile a (by decide) u m (endStock y) l
    (by change credit (n+14) (h+1)≤378;unfold credit at *;omega))

theorem long (hn : 2≤n) (d : Distance x n h) (g : Mark (steps x (12*h)) n (register true))
    (y : drop x n=prefixTape (command true true .down) (prefixTape [false,false] s))
    (l : Stable s) (o : credit n h≤0) : Quiet x n 818 := by
  have f : Guard (register true) (register true) (command true true .down) 44 0 :=
    Guard.follow (inputs true true true) longGuard
  have r := f.quiet hn d g y (prepend _ l) o
  obtain ⟨u,m⟩ := move f.works hn d g y (prepend _ l)
  exact adjacent r (over (by omega) u m (endStock y) l (by
    rw [(shape _ _ _).2];unfold credit at *;omega))

end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
