import Rule30.TwoSixValveArchiveDigit

/-!
Fixed source and receiver wires. Compare the Y-positive bit of
the earlier record to the X-zero bit of the later record, without
an external conditional choice or a supplied phase date.
-/
namespace Rule30.Two.Six.Valve.Archive
open Ray.Field (Board Calibrated)
open Ray (Label)
open Track (Machine Line Listen)
open Dual (offset Encodes)
open Log (Entry)
variable {m : Nat}

def Cross (s : Board) (u v : Machine m) (k : Nat) :=
  ∃ z, Listen s v.port z ∧ Flight s z v.port.now (offset v) (offset u+2) k

def Route (s : Board) (u v : Machine m) (k : Nat) (q : Machine m) :=
  Cross s u v k ∧ Reload (arrival s v k) u v 1 q

structure Link (s : Board) (u v : Machine m) (k : Nat) : Prop where
  live : (arrival s v k).read (offset v)=(s.after u.port.now).read (offset u+2)
  earlier : ∀ j, j<offset v → (arrival s v k).read j=(s.after v.port.now).read j
  timing : k=2^(offset v)*factor s v.port.now (offset v) (offset u+2)

variable {s : Board} {u v q : Machine m} {a c : Entry m} {k y : Nat} {j l : Label m}

theorem cross (h : Calibrated s) (g : Encodes s u a) (t : Encodes s v c)
    (r : Earlier s u v) : ∃ k, Cross s u v k := by
  obtain ⟨z,f⟩ := t.listen
  have b := g.extent
  have x := t.extent
  have w := r.room
  exact ⟨_,z,f,first h f.1 (by omega) (by omega) v.port.now⟩

theorem Cross.link (h : Calibrated s) (g : Encodes s u a) (t : Encodes s v c)
    (r : Earlier s u v) (e : Cross s u v k) : Link s u v k := by
  obtain ⟨z,f,x⟩ := e
  have b := g.extent
  have w := r.room
  have l := t.extent
  obtain ⟨p,y⟩ := x.transfer h f.1 (by omega) (by omega)
  exact ⟨p.trans (r.same _ b),y,x.exact h f.1 (by omega) (by omega)⟩

theorem Link.wait (h : Calibrated s) (g : State s u ⟨j,0,y⟩) (t : State s v ⟨l,1,y⟩)
    (r : Earlier s u v) (e : Link s u v k) : k=2^(offset v)*(if y=0 then 2 else 1) := by
  have b := g.choose_spec.1.extent
  rw [e.timing,factor,Pipe.read h,Pipe.read h,r.same _ b,g.raw.2,t.raw.1]
  cases y <;> simp

theorem Link.saved (e : Link s u v k) (r : Earlier s u v) (g : Encodes s u a) :
    Saved (arrival s v k) (Ray.ROM.length m) u.first (a.2.map Dual.symbol) := by
  have l := r.room
  exact Archive.saved g (fun i t => (e.earlier i (by omega)).trans (r.same i t))

theorem Link.prior (e : Link s u v k) (g : Encodes s v c) :
    ∃ w, Square.Prefix (arrival s v k) (Ray.ROM.length m) w ∧ v.first=w.length := by
  obtain ⟨w,r,f⟩ := g.record
  refine ⟨w,⟨(Log.legal_both.mp r.tape.symbols).1,?_⟩,f⟩
  intro j l
  have x := r.tape.word j (by simp;omega)
  rw [List.getElem_append_left l] at x
  have p : Log.address (Ray.ROM.length m) j+2<offset v := by
    rw [offset,f];unfold Log.address;omega
  rw [←x,Log.cell,Log.cell,e.earlier _ (by omega),e.earlier _ (by omega),e.earlier _ p]

theorem Link.pinned (e : Link s u v k) (g : State s u ⟨j,0,y⟩) (a : Entry m) :
    Square.Pinned (arrival s v k) (offset v) 1 (Dual.symbol (data (revised a v.pc y).2 0)) := by
  intro r f
  have : r=0 := by omega
  subst r
  rw [Nat.add_zero,e.live,g.raw.2,low]

end Rule30.Two.Six.Valve.Archive
