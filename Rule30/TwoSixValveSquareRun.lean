import Rule30.TwoSixValveSquareProgram

/-!
Run the unchanged dual-predicate machine with a different initial
key. Every even checkpoint has the full three-bit form, including
the zero spacer. This property applies also to a resumed sweep.
-/
namespace Rule30.Two.Six.Valve.Square
open Ray (Table)
open Ray.Field (Board Calibrated)
open Track (Machine Listen Output)
open Dual (coded Run Encodes Dispatch)
variable {m : Nat}

def key (p : Table m) (c : Ray.State m) := Rail.key p (coded (start c))

abbrev Reach (s : Board) (p : Table m) (c : Ray.State m) :=
  Run s (key p c) p (coded (start c))

def active (p : Table m) (c : Ray.State m) (n : Nat) :=
  iterateSource (Finite.step p) (start c) n

theorem valid (c : Ray.State m) : Log.valid (start c) :=
  ⟨by simp [start,size],digits (read _ _)⟩

theorem visible (p : Table m) (c : Ray.State m) (n : Nat) :
    let z := active p c n
    let r := iterateSource (Two.step p) c n
    z.1=r.pc ∧ data z.2=digit (number r.x r.y) := by
  have e := view p c n
  simp only [model,Finite.view,State.mk.injEq] at e
  exact e

variable {s : Board} {p : Table m} {c : Ray.State m} {u v : Machine m} {n : Nat}

theorem represents (h : Calibrated s) (r : Head s) (g : Reach s p c n u) :
    Encodes s u (active p c n) := by
  induction n generalizing u with
  | zero =>
    cases g with
    | initial e => exact Dual.initial h (valid _) e
  | succ n ih =>
    cases g with
    | more y t =>
      obtain ⟨_,f,k,_⟩ := (ih y).step r p
      rw [t.unique f,active,Log.next_step]
      exact k

theorem runs (h : Calibrated s) (r : Head s) (p : Table m) (c : Ray.State m) (n : Nat) :
    ∃ u, Reach s p c n u := by
  induction n with
  | zero =>
    obtain ⟨_,t⟩ := Track.prime h (key p c) (coded (start c))
    exact ⟨_,.initial t⟩
  | succ n ih =>
    obtain ⟨_,g⟩ := ih
    obtain ⟨_,e,_⟩ := (represents h r g).step r p
    exact ⟨_,.more g e⟩

theorem reported (h : Calibrated s) (r : Head s) (g : Reach s p c (n+1) u) :
    Output s u true ↔ Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  cases g with
  | more y t =>
    obtain ⟨_,f,_,l⟩ := (represents h r y).step r p
    rw [t.unique f]
    rw [active,←Log.next_step (Finite.step p)] at l
    change Output s _ (Grid.bit p (active p c (n+1)).1) at l
    rw [(visible p c (n+1)).1] at l
    rw [Two.stopped,←Grid.bit_iff]
    exact ⟨fun v => l.unique v,fun e => by rw [e] at l;exact l⟩

theorem state (p : Table m) (c : Ray.State m) (n : Nat) :
    let z := active (table p) (config c) (2*n)
    let r := config (iterateSource (Two.step p) c n)
    z.1=r.pc ∧ data z.2=digit (number r.x r.y) := by
  have e := visible (table p) (config c) (2*n)
  rw [checkpoint] at e
  exact e

theorem physical {v : Machine (count m)} (h : Calibrated s) (r : Head s)
    (g : Reach s (table p) (config c) (2*n) v) {z : Track.Line} (e : Listen s v.port z) :
    let a := iterateSource (Two.step p) c n
    let f := Track.raw s z v.port.now
    let i := Dual.offset v
    v.pc=ready a.pc ∧ f i=decide (a.x=0) ∧ f (i+1)=false ∧ f (i+2)=decide (0<a.y) := by
  have y := represents h r g
  have l := y.stored e
  obtain ⟨u,q⟩ := state p c n
  rw [q,config,symbol] at l
  have same : ∀ a b c x y z, Log.triple a b c=Log.triple x y z →
      a=x ∧ b=y ∧ c=z := by decide
  exact ⟨y.pc.trans u,same _ _ _ _ _ _ l⟩

end Rule30.Two.Six.Valve.Square
