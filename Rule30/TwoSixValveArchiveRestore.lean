import Rule30.TwoSixValveArchiveFlight

/-!
Restore arbitrarily large earlier registers under the current
program counter on the very same physical evolution. The interface
uses measured positions, equality, and the earlier digit count.
-/
namespace Rule30.Two.Six.Valve.Archive
open Ray.Field (Board Calibrated)
open Track (Machine Line Listen)
open Dual (offset Encodes)
open Log (Entry)
variable {m : Nat}

def Restore (s : Board) (u v : Machine m) (b : Bool) (k : Nat) (q : Machine m) :=
  (∃ z, Trip s u v b z k) ∧ Reload (arrival s v k) u v (Square.span b) q

structure Delivered (s : Board) (u v : Machine m) (b : Bool) (k : Nat) (q : Machine m)
    (a : Entry m) : Prop where
  received : Received s u v b k
  restore : Square.Recover (arrival s v k) v.first (Square.span b) (v.pc,a.2) q
  encoded : Encodes (arrival s v k) q (v.pc,a.2)

variable {s : Board} {u v q f : Machine m} {a c : Entry m} {b : Bool} {k d : Nat}

theorem replay (h : Calibrated s) (g : Encodes s u a) (r : Earlier s u v)
    (e : Received s u v b k) :
    Reload (arrival s v k) u v (Square.span b) q ↔
    Square.Recover (arrival s v k) v.first (Square.span b) (v.pc,a.2) q := by
  apply reload (h.after _) (by unfold Square.span;split <;> decide)
    (e.saved r g) g.digits (by rw [g.digits];exact g.valid.1)
  rw [←Dual.Pulse.layout g]
  exact r.room

theorem establish (h : Calibrated s) (g : Encodes s u a) (t : Encodes s v c)
    (e : Received s u v b k) (y : Compatible s u v b) :
    ∃ q, Delivered s u v b k q a := by
  obtain ⟨w,p,d⟩ := e.prior t
  have u0 := e.pinned g y
  rw [offset,d] at u0
  obtain ⟨q,f0,z⟩ := Square.resume (h.after _) p (a:=(v.pc,a.2)) g.valid
    (by unfold Square.span;split <;> decide) u0
  exact ⟨q,e,by rw [d];exact f0,z⟩

theorem restore (h : Calibrated s) (g : Encodes s u a) (t : Encodes s v c)
    (r : Earlier s u v) (y : Compatible s u v b) : ∃ k q, Restore s u v b k q := by
  obtain ⟨z,k,f0⟩ := start h g t r b
  have e := f0.arrive h g t r
  obtain ⟨q,w⟩ := establish h g t e y
  exact ⟨k,q,⟨z,f0⟩,(replay h g r e).mpr w.restore⟩

theorem Restore.delivered (h : Calibrated s) (g : Encodes s u a) (t : Encodes s v c)
    (r : Earlier s u v) (y : Compatible s u v b) (f0 : Restore s u v b k q) :
    Delivered s u v b k q a := by
  obtain ⟨⟨_,f1⟩,m0⟩ := f0
  have e := f1.arrive h g t r
  obtain ⟨w,f2⟩ := establish h g t e y
  rw [((replay h g r e).mp m0).unique f2.restore]
  exact f2

theorem Restore.unique (h : Calibrated s) (g : Encodes s u a) (t : Encodes s v c)
    (r : Earlier s u v) (x : Restore s u v b k q) (y : Restore s u v b d f) :
    k=d ∧ q=f := by
  obtain ⟨⟨_,a0⟩,w⟩ := x
  obtain ⟨⟨_,a1⟩,p⟩ := y
  have e := a0.arrive h g t r
  have l := e.timing.trans (a1.arrive h g t r).timing.symm
  subst d
  exact ⟨rfl,((replay h g r e).mp w).unique ((replay h g r e).mp p)⟩

theorem Delivered.wire (h : Calibrated s) (e : Delivered s u v b k q a) :
    (s.after (v.port.now+k+q.port.now)).read (site q b)=(s.after u.port.now).read (site u b) := by
  have l : q.first=v.first := by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := e.restore
    rfl
  have r : site q b=site v b := by simp only [site,offset,l]
  rw [←Log.after_add,r]
  exact (e.restore.kept (h.after _) (by unfold site offset Square.span shift;omega)).trans e.received.live

end Rule30.Two.Six.Valve.Archive
