import Rule30.BobbinLogicTailBoundaryGap
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairMeterRead

/-! Connect the ten-low latch to a meter zero probe. Directly storing
the saturating latch age would need a many-to-one reset on every high.
Instead a legal signed update maintains the Hamming weight of a moving
ten-bit window. This requires access to the current and delayed bits.
The physical test is the raw probe at the *next* cut, gated by the old bit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort
open HiddenTile.Ivy.Fifo (Word)
open Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair
open Relay.Shadow.Control (drop)
open RingScan (steps)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Meter keys preserve distinct legal register states. -/
theorem injective (a : Meter.Key) (p q : Bits) (i j : Nat)
    (u : a.ok p i) (v : a.ok q j) (e : a.move p=a.move q)
    (h : a.update p i=a.update q j) : p=q ∧ i=j := by
  have cancel : ∀b : Bool,∀p q : Bits,
      (Meter.Key.mk b (fun _ => 1)).move p=(Meter.Key.mk b (fun _ => 1)).move q → p=q := by
    rintro b ⟨r,s⟩ ⟨t,u⟩
    cases b <;> cases r <;> cases s <;> cases t <;> cases u <;> decide
  have c := cancel a.clockwise _ _ e
  subst q
  unfold Meter.Key.ok at u v
  unfold Meter.Key.update at h
  exact ⟨rfl,by omega⟩

inductive Path : List Meter.Key → Bits → Nat → Bits → Nat → Prop
  | stop {p i} : Path [] p i p i
  | step {a : Meter.Key} {l p i r k} (u : a.ok p i)
      (h : Path l (a.move p) (a.update p i) r k) : Path (a::l) p i r k

theorem lock {l : List Meter.Key} {p q r : Bits} {i j k : Nat}
    (a : Path l p i r k) (b : Path l q j r k) : p=q ∧ i=j := by
  induction a generalizing q j with
  | stop => cases b;exact ⟨rfl,rfl⟩
  | step u _ ih =>
    cases b with
    | step v c =>
      obtain ⟨g,h⟩ := ih c
      exact injective _ _ _ _ _ u v g h

def wait (z : Nat) : Word → Nat
  | [] => z
  | b::w => wait (rise z b) w
def age (w : Word) := wait 10 w

theorem wait.append (z : Nat) (w : Word) (b : Bool) :
    wait z (w++[b])=rise (wait z w) b := by
  induction w generalizing z with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,wait,ih,wait]

theorem count (z : Nat) (w : Word) (h : z≤10) :
    (w.count true=0 → wait z w=min 10 (z+w.length)) ∧
    (0<w.count true → wait z w<w.length) := by
  induction w generalizing z with
  | nil => simp [wait];omega
  | cons a u ih =>
    cases a with
    | false =>
      obtain ⟨s,t⟩ := ih (min 10 (z+1)) (by omega)
      simp [wait,rise,List.count_cons,List.length_cons]
      constructor
      · intro b
        rw [s (by simpa using b)]
        omega
      · intro b
        exact Nat.lt_succ_of_lt (t (by simpa using b))
    | true =>
      obtain ⟨s,t⟩ := ih 0 (by omega)
      simp [wait,rise]
      by_cases e : u.count true=0
      · rw [s e];omega
      · exact Nat.lt_succ_of_lt (t (by omega))

theorem full (w : Word) (l : w.length=10) : age w=10 ↔ w.count true=0 := by
  obtain ⟨a,b⟩ := count 10 w (by decide)
  unfold age
  constructor
  · intro g
    apply Classical.byContradiction
    intro h
    have := b (by omega)
    omega
  · intro h;rw [a h];omega

theorem update (a b : Bool) (u : Word) (l : u.length=9) :
    age (u++[b])=rise (age (a::u)) b := by
  have c (z : Nat) (e : z≤10) : wait z (u++[b])=wait 10 (u++[b]) := by
    have q : (u++[b]).length=10 := by simp [l]
    have f (w : Word) (p r : Nat) (k : 10≤p+w.length) (g : 10≤r+w.length)
        (hp : p≤10) (hr : r≤10) : wait p w=wait r w := by
      induction w generalizing p r with
      | nil => simp [wait] at *;omega
      | cons d w ih =>
        rw [List.length_cons] at k g
        cases d with
        | true => rfl
        | false =>
          rw [wait,wait]
          apply ih <;> simp [rise] <;> omega
    exact f _ _ _ (by omega) (by omega) e (by decide)
  unfold age
  rw [wait,←wait.append]
  exact (c (rise 10 a) (by cases a <;> simp [rise] <;> omega)).symm

theorem trigger (a b : Bool) (u : Word) (l : u.length=9) :
    (a && decide ((u++[b]).count true=0))=edge (age (a::u)) b := by
  have t : age (a::u)=9 ↔ a=true ∧ u.count true=0 := by
    obtain ⟨s,f⟩ := count (rise 10 a) u (by cases a <;> simp [rise] <;> omega)
    unfold age
    rw [wait]
    by_cases e : u.count true=0
    · rw [s e,l]
      cases a <;> simp [e,rise] <;> omega
    · have := f (by omega)
      simp [e];omega
  cases b <;> simp [edge,t,List.count_append]

def key (a b : Bool) : Meter.Key :=
  ⟨true,fun _ => if a=b then 1 else if b then 2 else 0⟩

theorem action (a b : Bool) (u : Word) (p : Bits) :
    (key a b).ok p ((a::u).count true) ∧
    (key a b).update p ((a::u).count true)=(u++[b]).count true := by
  cases a <;> cases b <;> simp [key,Meter.Key.ok,Meter.Key.update,
    List.count_cons,List.count_append] <;> omega

theorem contact {x s : RingScan.Tape} {n : Nat} {p : Bits} {a b : Bool} {u : Word}
    (hn : 2≤n) (l : u.length=9) (h : Meter.State x n ((a::u).count true) p)
    (d : drop x n=(key a b).load s)
    (o : Meter.Open (steps x 1212) (n+1854)) :
    Meter.State (steps x 1212) (n+1854) ((u++[b]).count true) ((key a b).move p) ∧
    drop (steps x 1212) (n+1854)=s ∧
    Meter.probe x n=decide (age (a::u)=10) ∧
    (a && Meter.probe (steps x 1212) (n+1854))=edge (age (a::u)) b := by
  obtain ⟨t,e⟩ := action a b u p
  obtain ⟨g,h',r⟩ := (key a b).tick hn h d t
  rw [e] at h'
  refine ⟨h',r,?_,?_⟩
  · simp only [g,full (a::u) (by simp [l])]
  · rw [h'.zero (by omega) o,trigger a b u l]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort
