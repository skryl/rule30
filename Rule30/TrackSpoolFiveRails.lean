import Rule30.TrackSpoolFiveBoundary

/-! Raw positions for five mutually exclusive possible writes.
The reader takes three single-bit choices on each incoming panel.
The choices select the locations of repeated data, without tracing
a parity carry across the lanes. Each singleton uses one site of
the 100-cell transient. -/
namespace Rule30.TrackSpool.Five
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

inductive Rail where
  | outer | odd | inner | secondCold | fourthCold
  deriving Repr, DecidableEq

def probe (x : Row) (s : Nat) (z : Int) (i j : Nat) :=
  x (z-↑(20*i+j:Nat)+↑s)

namespace Rail
def id : Rail → Nat | outer => 0 | odd => 1 | inner => 2 | secondCold => 3 | fourthCold => 4
def on (u : Count) (b : Bool) : Rail → Bool
  | outer => decide (u=.zero ∨ u=.four) && b
  | odd => u.odd && b
  | inner => decide (u=.two) && b
  | secondCold => decide (u=.one) && !b
  | fourthCold => decide (u=.three) && !b

def read (x : Row) (s : Nat) (z : Int) (r j : Nat) : Rail → Bool
  | outer => if probe x s z 0 14 then probe x s (Second.post z r) j 14 else probe x s z j 15
  | odd => if probe x s z 0 7 then probe x s (Second.post z r) j 7 else probe x s z j 7
  | inner => if probe x s z 0 16 then probe x s (Second.post z r) j 10 else probe x s z j 16
  | secondCold => x (Second.origin z r-21+↑s)
  | fourthCold => x (Second.origin z r-41+↑s)

def zero (x : Row) (s : Nat) (z : Int) (i k : Nat) (v : Rail) :=
  probe x s z (48*(5*i+v.id)+k) 1
end Rail

variable {x : Row} {z : Int} {s r i j k n : Nat} {b : Bool} {u : Count} {bs : Word}

theorem point (h : Cross.view x s z (Second.width r)=Cross.fill (panel u) r)
    (l : i<r) (a : j<20) : probe (run x s) s z i j=(panel u)[j]?.getD false := by
  rw [stripe h l a];rfl

theorem wires (h : Live x s z u r (b::bs)) (v : Rail) (a : u.valid b) (l : j<r) :
    v.read (run x s) s z r j=v.on u b := by
  obtain ⟨f,c,g⟩ := parts h
  have s1 := Cross.look x s (Second.origin z r) 100 21 (by decide)
  have s2 := Cross.look x s (Second.origin z r) 100 41 (by decide)
  rw [c,(singles u b).1] at s1
  rw [c,(singles u b).2] at s2
  have h0 : 0<r := by omega
  cases v
  · rw [Rail.read,point f h0 (by decide),point g l (by decide),point f l (by decide)]
    cases u <;> cases b <;> first | rfl | simp [Count.valid] at a
  · rw [Rail.read,point f h0 (by decide),point g l (by decide),point f l (by decide)]
    cases u <;> cases b <;> rfl
  · rw [Rail.read,point f h0 (by decide),point g l (by decide),point f l (by decide)]
    cases u <;> cases b <;> rfl
  · exact (Option.some.inj s1).symm
  exact (Option.some.inj s2).symm

theorem dark (h : Live x s z u r (b::bs)) (v : Rail) (l : 240*(i+1)≤r) (a : k<48) :
    v.zero (run x s) s z i k=false := by
  have g : v.id≤4 := by cases v <;> decide
  rw [Rail.zero,point (parts h).1 (by omega) (by decide),(marks _).1];rfl

def tap (x : Row) (s : Nat) (z : Int) (r m : Nat) (which : Bool) :=
  let endPos := Second.post (Second.tail z r m) r
  if which then probe x s endPos (r-1) 8 else !probe x s endPos (r-1) 7

theorem cursor (h : Live x s z .zero r bs) (ne : bs≠[]) (l : 0<r) (which : Bool) :
    tap (run x s) s z r bs.length which=
      if which then (Count.zero.finish bs).second else (Count.zero.finish bs).p := by
  have t := lastPanel (n:=0) h ne
  rw [Nat.zero_add] at t
  rw [Count.total]
  have g : r-1<r := by omega
  cases which
  · simp only [tap,Bool.false_eq_true,↓reduceIte,point t g (show 7<20 by decide),
      (marks _).2.1];rfl
  simp only [tap,↓reduceIte,point t g (show 8<20 by decide),(marks _).2.2.1];rfl

end Rule30.TrackSpool.Five
