import Rule30.Quad.GliderRhythmMemory

/-!
A chain of remote writes and word tests, in any order. The same
physical preparation handles every decision and the final payload.
Locations and scheduled gate times depend on widths alone.
-/
namespace Rule30.Quad.Glider.Rhythm
open Packet Ruler
open Courier (Below)

inductive Op where
  | test (w : List Bool)
  | read (n : Nat) (b : Bool)

abbrev Program := List Op

def Op.span : Op → Nat
  | .test w => width w
  | .read n _ => 2*wait n+999

def Op.time : Op → Nat
  | .test w => duration w
  | .read n _ => wait n+744

def Op.eval (q : Bool) : Op → Bool
  | .test w => result q w
  | .read _ b => b ^^ q

def Op.load (j : Int) : Op → Row → Row
  | .test w,y => prep j w y
  | .read n b,y => memory (index j n) n b y

def Op.endAt (g : Op) (j : Int) := j-↑g.span

@[simp] theorem readAt (n : Nat) (b : Bool) (j : Int) :
    (Op.read n b).endAt j=index j n-999 := by
  simp only [Op.endAt,Op.span,index]
  omega

def compile (j : Int) : Program → Row → Row
  | [],y => y
  | g::gs,y => g.load j (compile (g.endAt j) gs y)

def size : Program → Nat
  | [] => 0
  | g::gs => g.span + size gs

def steps : Program → Nat
  | [] => 0
  | g::gs => g.time + steps gs

def fold (q : Bool) : Program → Bool
  | [] => q
  | g::gs => fold (g.eval q) gs

structure Machine (x : Row) (j : Int) (q : Bool) (gs : Program) (y : Row) : Prop where
  port : Port x j q
  ready : Below x (compile j gs y) j

variable {x y : Row} {j : Int} {q b : Bool} {w : List Bool} {n : Nat}
variable {g : Op} {gs : Program}

theorem Machine.step (h : Machine x j q (g::gs) y) :
    Machine (frame x g.time) (g.endAt j) (g.eval q) gs y := by
  cases g with
  | test w =>
    obtain ⟨p,z⟩ := stage (y:=compile (next j w) gs y) h.ready h.port
    exact ⟨p,z⟩
  | read n b =>
    rw [readAt]
    have a := h.ready
    rw [compile,readAt] at a
    obtain ⟨p,z⟩ := remote (n:=n) (b:=b) (y:=compile (index j n-999) gs y) a h.port
    exact ⟨p,z⟩

theorem Machine.write (h : Machine x j q (.test w::gs) y) :
    x j=q ∧ x (j-2)=true ∧ frame x 1 (j-2)=(!q) := by
  have a := reserved (w:=w) (y:=compile (next j w) gs y) h.ready
  exact ⟨h.port.bit,by simpa using (a 0 (by decide)).symm,(h.port.write a).1⟩

theorem Machine.cross (h : Machine x j q (.test w::gs) y) :
    let k := next j w
    let t := service w+46*lag q w
    Quiet (frame x 1) k 42 t ∧ Has (frame x (duration w+46*lag q w)) k 20 0x7d57 :=
  crossing (y:=compile (next j w) gs y) h.ready h.port

/-- Diagnostic only. The zero written on a slow launch is replaced
with one before the next tick. Even after the intervention the
remaining program and payload are still prepared. -/
theorem Machine.redirect (h : Machine x j true (.test w::gs) y) :
    Machine (frame (Courier.set (frame x 1) (j-2) true) (service w)) (next j w)
      (result false w) gs y := by
  obtain ⟨p,z⟩ := substitute (y:=compile (next j w) gs y) h.ready h.port
  exact ⟨p,z⟩

theorem Machine.read (h : Machine x j q (.read n b::gs) y) :
    let k := index j n
    (∀ i<wait n, frame x i k=b) ∧ frame x (wait n) k=(b ^^ q) ∧
      frame x (wait n+744) (k-999)=frame x (wait n) k := by
  have e := h.ready
  rw [compile,Op.load,readAt] at e
  have gap := (approach e h.port).1
  rw [show wait n=2*n+1+1 by unfold wait;omega] at gap
  have r := (contact e h.port).2.1
  have a := h.step.port.bit
  rw [readAt] at a
  exact ⟨fun i hi => (gap.wait i (by unfold wait at hi;omega)).1,r,a.trans r.symm⟩

/-- Diagnostic only. Replace the written bit at the very tick at
which the incoming command meets it. -/
theorem Machine.replace (h : Machine x j q (.read n b::gs) y) (v : Bool) :
    Machine (frame (Courier.set (frame x (wait n)) (index j n) v) 744)
      (index j n-999) v gs y := by
  have a := h.ready
  rw [compile,Op.load,readAt] at a
  obtain ⟨p,z⟩ := change a h.port v
  exact ⟨p,z⟩

theorem Machine.append (pre : Program) (h : Machine x j q (pre++gs) y) :
    Machine (frame x (steps pre)) (j-↑(size pre)) (fold q pre) gs y := by
  induction pre generalizing x j q with
  | nil => simpa only [List.nil_append,steps,origin,size,Int.natCast_zero,Int.sub_zero,fold] using h
  | cons f pre ih =>
    rw [List.cons_append] at h
    rw [steps,size,fold,add,show j-↑(f.span+size pre:Nat)=f.endAt j-↑(size pre) by
        unfold Op.endAt;omega]
    exact ih h.step

theorem Machine.finish (h : Machine x j q gs y) :
    let z := frame x (steps gs)
    Port z (j-↑(size gs)) (fold q gs) ∧ Below z y (j-↑(size gs)) := by
  have a := Machine.append (gs:=[]) gs (by rwa [List.append_nil] : Machine x j q (gs++[]) y)
  exact ⟨a.port,a.ready⟩

end Rule30.Quad.Glider.Rhythm
