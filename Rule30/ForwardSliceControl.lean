import Rule30.ForwardSliceProgram

/-!
Defer appends while an original symbol still leads the queue.
At each address also prepare the phase for the case where the
initial tape ends here. On the first empty *initial* probe switch
to this phase. Only the resulting active reading may report.
-/
namespace Rule30.ForwardSlice
open Rotor.Front.Pair.Compass
open Queue (code panel launch limit phase skip)
open Pulse (Word)
open CTS (Program Config initial next)

structure Control where
  elapsed : Nat
  head : Nat
  bound : Nat
  reserve : Option Nat
  deriving DecidableEq, Repr

def start : Control := ⟨0,0,0,some 0⟩

def Control.time (c : Control) (n : Nat) :=
  match c.reserve with
  | none => c.elapsed
  | some z => c.elapsed+2^n*z

def Control.endAt (c : Control) (n : Nat) :=
  if c.reserve.isSome then n+c.bound else c.bound

def Control.lock (c : Control) : Control :=
  ⟨c.time c.head,c.head,c.endAt c.head,none⟩

def Control.resolve (c : Control) : Option Bool → Option Bool → Control × Option Bool
  | some b,_ => (c,some b)
  | none,x => (c.lock,x)

def Control.move (c : Control) (r : Device) (b : Bool) : Control :=
  let q := 2^c.bound*r.amount c.head b
  let t := c.elapsed+skip c.head b
  let k := c.bound+r.room c.head b
  match c.reserve with
  | none => ⟨t+q,c.head+3,k,none⟩
  | some z => ⟨t,c.head+3,k,some (z+q)⟩

structure Tracks {p : Program} (w : Word) (c : Control) (v : Config p) : Prop where
  turn : v.phase=phase p c.head
  full : limit c.head v.tape=c.endAt (limit 0 w)
  actual : launch 0 w+c.time (limit 0 w)=launch c.head v.tape
  prior : c.reserve.isSome → ∃ u tail : Word,
    v.tape=u++tail ∧ limit c.head u=limit 0 w ∧ launch 0 w+c.elapsed=launch c.head u

theorem initialTrack (p : Program) (w : Word) : Tracks w start (initial p w) := by
  refine ⟨Fin.ext (by simp [initial,start,phase]),?_,?_,?_⟩
  · simp [start,Control.endAt,initial]
  · simp [start,Control.time,initial]
  exact fun _ => ⟨w,[],(List.append_nil _).symm,rfl,rfl⟩

theorem Control.locked {c : Control} (g : c.reserve=none) : c.lock=c := by
  simp [lock,time,endAt,g]
  rw [←g]

theorem Control.shift (c : Control) (r : Device) (b : Bool) (n : Nat) :
    (c.move r b).time n=
      c.time n+(skip c.head b+2^(c.endAt n)*r.amount c.head b) ∧
    (c.move r b).head=c.head+3 ∧
    (c.move r b).endAt n=c.endAt n+r.room c.head b ∧
    (c.move r b).reserve.isSome=c.reserve.isSome ∧
    (c.reserve.isSome → (c.move r b).elapsed=c.elapsed+skip c.head b) := by
  cases g : c.reserve <;>
    simp [move,time,endAt,g,Nat.mul_add,Nat.pow_add,Nat.mul_assoc,Nat.add_assoc] <;> omega

variable {p : Program} {w : Word} {f : Source} {v : Config p} {c : Control}

theorem Tracks.atEnd (h : Tracks w c v) (e : c.head=limit 0 w) :
    Tracks w c.lock v := by
  refine ⟨h.turn,?_,?_,by simp [Control.lock]⟩
  · simpa only [Control.lock,Control.endAt,Option.isSome_none,Bool.false_eq_true,
      if_false,←e] using h.full
  · change launch 0 w+c.time c.head=launch c.head v.tape
    simpa only [←e] using h.actual

/-- A correct resolution carries the genuine launch clock, the
actual head, and evidence that any deferred portion is still ahead. -/
structure Resolved {p : Program} (w : Word) (v : Config p)
    (z : Control × Option Bool) : Prop where
  tracked : Tracks w z.1 v
  head : z.2=v.tape.head?
  left : z.1.reserve.isSome → z.1.head<limit 0 w

def response (f : Source) (r : Device) (c : Control) (i k : Nat) :=
  c.resolve (fetch f r.P c.elapsed c.head i k) (fetch f r.P (c.time c.head) c.head i k)

theorem Tracks.resolved (h : Tracks w c v) (g : genuine p w f) :
    Resolved w v (response f (device p) c (depth p (c.head+1)) (depth p (c.head+2))) := by
  rw [response,period]
  cases z : c.reserve with
  | none =>
    have y := h.actual
    simp only [Control.time,z] at y ⊢
    rw [g.head y]
    have e : c.resolve v.tape.head? v.tape.head?=(c,v.tape.head?) := by
      cases v.tape.head? <;> simp [Control.resolve,Control.locked z]
    rw [e]
    exact ⟨h,rfl,by simp [z]⟩
  | some z' =>
    obtain ⟨u,v',t,m,a⟩ := h.prior (by simp [z])
    rw [g.head a]
    cases u with
    | nil =>
      have k : c.head=limit 0 w := by simpa [limit] using m
      have t := h.actual
      rw [←k] at t
      rw [g.head t]
      exact ⟨h.atEnd k,rfl,by simp [Control.resolve,Control.lock]⟩
    | cons b u =>
      refine ⟨h,by simp [Control.resolve,t],?_⟩
      change c.reserve.isSome → c.head<limit 0 w
      rw [←m,limit,List.length_cons]
      omega

end Rule30.ForwardSlice
