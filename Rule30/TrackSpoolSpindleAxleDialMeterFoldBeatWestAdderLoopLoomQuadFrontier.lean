import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadForever

/-!
Refine the deterministic frontier by branching on one fresh bit
before a group of pulses. A certificate may discard every higher
bit, so this is independent of the unseen eastern continuation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
open Commands (Op)
open Carrier (ray)
open Packet (Has)
open Plan.Packed (join)
set_option maxRecDepth 8200
set_option maxHeartbeats 3200000

abbrev Book := List (List Op × Span)
def page (s : Span) (w : List Op) (v : Span) (b : Bool) : Bool :=
  let r := w.foldl extend (s.1+1,Plan.Packed.join 1 s.1 s.2 b.toNat)
  decide (v.1≤r.1) && Packet.agree v.1 r.2 v.2

def script : Book → List Op
  | [] => []
  | (w,_)::a => w++script a

def check : Book → Span → Span → Bool
  | [],s,r => s==r
  | (w,v)::a,s,r => page s w v false && page s w v true && check a v r

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {s v r : Span} {w : List Op} {a : Book}

theorem segment (h : Known x t j s) (g : Feed x t j w)
    (e : page s w v false && page s w v true) : Known x (t+w.length) j v := by
  let d := ray x t (j+1+s.1)
  have u : page s w v d := by
    rw [Bool.and_eq_true] at e
    cases d
    · exact e.1
    · exact e.2
  have f : Has (ray x t) (j+1+s.1) 1 d.toNat := by
    intro i l
    have a : i=0 := by omega
    subst i
    rw [Int.natCast_zero,Int.add_zero]
    change d.toNat.testBit 0=d
    cases d <;> decide
  have k : Known x t j (s.1+1,Plan.Packed.join 1 s.1 s.2 d.toNat) := Packet.Has.append h f
  simp only [page,Bool.and_eq_true,decide_eq_true_eq] at u
  exact Packet.Has.replace (k.sweep g) u.1 u.2

theorem catList (u w : List Op) (p : Stream) : cat (u++w) p=cat u (cat w p) := by
  induction u with
  | nil => rfl
  | cons h u ih => rw [List.cons_append,cat,cat,ih]

theorem certify (h : Known x t j s) (g : Sends x t j (cat (script a) p))
    (e : check a s r) : Known x (t+(script a).length) j r := by
  induction a generalizing s t with
  | nil =>
    rw [check,beq_iff_eq] at e
    subst s;exact h
  | cons u a ih =>
    rcases u with ⟨w,v⟩
    rw [check,Bool.and_eq_true] at e
    rw [script,catList] at g
    obtain ⟨f,k⟩ := g.take
    rw [script,List.length_append,←Nat.add_assoc]
    exact ih (segment h f e.1) k e.2

def stem : Nat → Stream → Nat
  | 0,_ => 0
  | n+1,p => Plan.Packed.join 1 2 (digit (lower n p 0)) (stem n p)

theorem rise {n : Nat} (g : Sends x t j (lower n p))
    (b : Has (ray x t) (j+1) (2*n) (stem n p)) :
    Sends x t (j+2*↑n) p := by
  induction n generalizing j with
  | zero => simpa [lower] using g
  | succ n ih =>
    rw [stem,Nat.mul_succ,Nat.add_comm] at b
    obtain ⟨u,v⟩ := b.split
    have f : port x t (j+2)=lower n p 0 := by
      have z (q : Op) : (digit q).testBit 0=q.1 ∧ (digit q).testBit 1=q.2 := by
        obtain ⟨a,b⟩ := q;cases a <;> cases b <;> decide
      rw [port,show j+2-1=j+1 by omega]
      have m := u 0 (by decide)
      have l := u 1 (by decide)
      rw [(z _).1,Int.natCast_zero,Int.add_zero] at m
      rw [(z _).2,show j+1+↑(1:Nat)=j+2 by omega] at l
      exact Prod.ext m.symm l.symm
    rw [show j+2*↑(n+1:Nat)=j+2+2*↑n by omega]
    exact ih (Sends.move (p:=lower n p) g f)
      (by rw [show j+2+1=j+1+↑(2:Nat) by omega];exact v)

theorem behind {n k : Nat} {d : Nat} (h : Known x t j s)
    (l : n+k≤s.1) (e : Packet.agree k (s.2 >>> n) d) :
    Known x t (j+↑n) (k,d) := by
  have f : Has (ray x t) (j+↑n+1) k (s.2 >>> n) := by
    intro i u
    rw [Nat.testBit_shiftRight,h _ (by omega)]
    congr 1;omega
  exact f.replace (Nat.le_refl _) e

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
