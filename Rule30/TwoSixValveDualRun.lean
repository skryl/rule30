import Rule30.TwoSixValveDualEngine

/-!
Every instruction writes the next pair of physical predicates.
Their addresses are read from the scanned line. They advance
strictly into new taps on every transition, even during loops.
-/
namespace Rule30.Two.Six.Valve.Dual
open Ray (Table)
open Ray.Field (Board Calibrated)
open Track (Machine Listen Prime Output)
open Log (Entry)

variable {m : Nat}

def input (p : Table m) (c : Ray.State m) := Rail.key p (coded (Finite.initial c))

inductive Run (s : Board) (w : List Bool) (p : Table m) (a : Entry m) :
    Nat → Machine m → Prop where
  | initial {u : Machine m} : Prime s w a u → Run s w p a 0 u
  | more {n : Nat} {u v : Machine m} :
      Run s w p a n u → Dispatch s p u v → Run s w p a (n+1) v

abbrev Reach (s : Board) (p : Table m) (c : Ray.State m) :=
  Run s (input p c) p (coded (Finite.initial c))

variable {s : Board} {p : Table m} {c : Ray.State m} {n : Nat}
variable {a : Entry m} {w : List Bool} {u v : Machine m}

theorem Run.unique (g : Run s w p a n u) (l : Run s w p a n v) : u=v := by
  induction g generalizing v with
  | initial t => cases l with | initial e => exact t.unique e
  | more _ t ih =>
    cases l with
    | more g e => rw [←ih g] at e;exact t.unique e

theorem represented (h : Calibrated s) (r : Head s) (g : Reach s p c n u) :
    Encodes s u (Pipe.active p c n) := by
  induction n generalizing u with
  | zero =>
    cases g with
    | initial e => exact initial h (Log.valid.initial _) e
  | succ n ih =>
    cases g with
    | more y t =>
      obtain ⟨_,f,k,_⟩ := (ih y).step r p
      rw [t.unique f,Pipe.active,Log.next_step]
      exact k

theorem runs (h : Calibrated s) (r : Head s) (p : Table m) (c : Ray.State m) (n : Nat) :
    ∃ u, Reach s p c n u := by
  induction n with
  | zero =>
    obtain ⟨_,t⟩ := Track.prime h (input p c) (coded (Finite.initial c))
    exact ⟨_,.initial t⟩
  | succ n ih =>
    obtain ⟨u,g⟩ := ih
    obtain ⟨_,e,_⟩ := (represented h r g).step r p
    exact ⟨_,.more g e⟩

theorem reported (h : Calibrated s) (r : Head s) (g : Reach s p c (n+1) u) :
    Output s u true ↔ Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  cases g with
  | more y t =>
    obtain ⟨_,f,_,l⟩ := (represented h r y).step r p
    rw [t.unique f]
    rw [Pipe.active,←Log.next_step (Finite.step p),(Finite.record p c (n+1)).1] at l
    rw [Two.stopped,←Grid.bit_iff]
    exact ⟨fun v => l.unique v,fun e => by rw [e] at l;exact l⟩

theorem physical (h : Calibrated s) (r : Head s) (g : Reach s p c n u)
    {z : Track.Line} (l : Listen s u.port z) :
    let q := iterateSource (Two.step p) c n
    raw s u z true=decide (q.x=0) ∧ raw s u z false=decide (0<q.y) := by
  let q := iterateSource (Two.step p) c n
  have e := (represented h r g).cells l
  rw [Pipe.active,(Finite.record p c n).2.1] at e
  obtain ⟨x,y⟩ := Six.first q.x q.y
  change raw s u z true=decide (q.x=0) ∧ raw s u z false=decide (0<q.y)
  rw [e.1,e.2]
  unfold q at *
  constructor <;> apply decide_eq_decide.mpr <;> omega

theorem Encodes.extent (h : Encodes s u a) : offset u+2<u.port.width := by
  obtain ⟨w,k,e⟩ := h.record
  have l := h.valid.1
  rw [offset,k.index,e]
  simp only [Log.address,List.length_append,List.length_map]
  omega

theorem Dispatch.fresh (t : Dispatch s p u v) : offset u+2<offset v := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := t
  simp only [offset,Log.address];omega

theorem addresses (h : Calibrated s) (r : Head s) (g : Reach s p c n u)
    (t : Dispatch s p u v) :
    s.tap (offset v+2)<s.tap (offset v) ∧ s.tap (offset v)<s.tap (offset u+2) ∧
    s.tap (offset u+2)<s.tap (offset u) ∧ offset v+2<v.port.width :=
  ⟨h.rays.earlier (by omega),h.rays.earlier t.fresh,h.rays.earlier (by omega),
    (represented h r (Run.more g t)).extent⟩

theorem size (p : Table m) (c : Ray.State m) : (input p c).length=(Log.input p c).length := by
  change (Rail.key p _).length=(Rail.key p _).length
  rw [Rail.span,Rail.span]
  simp only [coded,Log.raw,List.length_append,List.length_map]

end Rule30.Two.Six.Valve.Dual
