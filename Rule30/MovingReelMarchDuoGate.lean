import Rule30.MovingReelMarchDuoScan

/-!
A single FIFO update with an arbitrary western continuation.
This transfers its computed pair directly to the storage writer.
-/
namespace Rule30.MovingReel.March.Duo
open Drive (Command)
open Cache (keep)
open Fifo (Gate emit first lane)
open Echo (route Has)
open Center.Reverse (word)

def gate (f : Gate) : List Command := [first,emit f,keep,keep,keep]

def gateSize (f : Gate) : (gate f).length=5 := rfl

theorem compatible (c : Command) (m v t w k : Nat) (s : List Nat) :
    Echo.verify c m 24 v t w k s=Fifo.verify c m v t w k s := by
  induction k generalizing t w s with
  | zero => rw [Echo.verify,Fifo.verify]
  | succ k ih => rw [Echo.verify,Fifo.verify,ih]

variable {p z : Row} {t x y m : Nat} {c : Command} {f : Gate} {a b : Bool}

theorem via (h : Echo.West (station z t) (Echo.field c p))
    (d : word (station z t) 0 24=x) (e : Fifo.Good c x y m) :
    Echo.West (station z (t+1)) p ∧ word (station z (t+1)) 0 24=y := by
  have v : Echo.Good c 24 x 24 y m := by unfold Echo.Good;rw [compatible];exact e
  have u := Echo.applyStep h d (by decide) v
  rw [Echo.compose] at u
  exact u

theorem pin {i : Nat} (h : word (station z i) 0 24=x) : lane z i=x.testBit 12 := by
  rw [←h,Center.word_bit _ _ (by decide),station,ForwardLoom.Braid.view]
  rfl

theorem active (h : Echo.West z (route (gate f) p)) (d : Has z (live a b)) :
    lane z 1=a ∧ lane z 2=b ∧
    Echo.West (station z 5) p ∧ Has (station z 5) (live b (f a b)) := by
  have q : Echo.Good first 24 (Fifo.pair a b) 24 (Fifo.front a b) (Fifo.firstCut a b) := by
    unfold Echo.Good;rw [compatible];exact Fifo.firstOK a b
  have e := Echo.applyStep (p:=route [emit f,keep,keep,keep] p) h
    (show word z 0 24=Fifo.pair a b from d) (by decide) q
  obtain ⟨s,g,k,l,r⟩ := Fifo.certified f a b
  have u := via (p:=route [keep,keep,keep] p) e.1 e.2 s
  have v := via (p:=route [keep,keep] p) u.1 u.2 k
  have w := via (p:=route [keep] p) v.1 v.2 l
  have m := via (p:=p) w.1 w.2 r
  refine ⟨(pin e.2).trans ?_,(pin u.2).trans g,m.1,m.2⟩
  cases a <;> cases b <;> rfl

theorem start (h : Echo.West z (route [keep,keep] p)) (d : word z 0 24=Fifo.source a b) :
    Echo.West (station z 2) p ∧ Has (station z 2) (live a b) := by
  have q : Echo.Good keep 24 (Fifo.source a b) 24 (Fifo.middle a b) (Fifo.startCut a b) := by
    unfold Echo.Good;rw [compatible];exact Fifo.startOK a b
  have e := Echo.applyStep (p:=route [keep] p) h d (by decide) q
  exact via (p:=p) e.1 e.2 (Fifo.loadOK a b)

end Rule30.MovingReel.March.Duo
