import Rule30.BobbinLogicTailPrimeCheck
import Rule30.RingChoiceBox

/-!
A passive plate of fixed width cannot return an entire non-clock stream
after an integral number of clock periods. A finite version bounds the
length of a delayed copy even when the source and tail are unrestricted.

Take snapshots at the ends of blocks. The new input block and the raw
bits determine the preceding raw bits by inverse scan. At the same time
they determine the new output block. If the output repeats the previous
input, this also recovers the preceding input. Thus the snapshot has
a deterministic predecessor. The clock snapshot is fixed under that
predecessor, so any excursion away from it has a finite lifetime.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Invariant
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.RingChoice.Box
set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem rewind {α : Type} (b : Bound α) (f : Nat → α) (p : α → α)
    (k : Nat) (z : p (f 0)=f 0) (h : ∀i<k+b.size,p (f (i+1))=f i) :
    f (k+1)=f 0 := by
  obtain ⟨i,j,l,r,e⟩ := b.collide (fun i => f (k+i))
  have back (a c : Nat) (e : f a=f (a+c)) (v : a+c≤k+b.size) :
      ∀ t, t≤a → f t=f (t+c) := by
    induction a with
    | zero =>
      intro t ht
      rw [show t=0 by omega]
      exact e
    | succ a ih =>
      intro t ht
      by_cases y : t=a+1
      · rw [y];exact e
      have u := congrArg p e
      rw [h a (by omega),show a+1+c=a+c+1 by omega,h _ (by omega)] at u
      exact ih u (by omega) _ (by omega)
  let c := j-i
  have eq := back (k+i) c (by rw [show k+i+c=k+j by unfold c;omega];exact e)
    (by unfold c;omega)
  have cyc : f c=f 0 := by simpa using (eq 0 (by omega)).symm
  have init (t : Nat) (ht : t≤c) : f t=f 0 := by
    have pull (a : Nat) (ha : a+t≤k+b.size) (e : f (a+t)=f 0) : f t=f 0 := by
      induction a with
      | zero => simpa using e
      | succ a ih =>
        rw [show a+1+t=a+t+1 by omega] at e
        apply ih (by omega)
        rw [←h (a+t) (by omega),e,z]
    apply pull (c-t) (by unfold c at *;omega)
    rwa [Nat.sub_add_cancel ht]
  have all (t : Nat) (ht : t≤k+1) : f t=f 0 := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases u : t≤c
      · exact init _ u
      have l' : 0<c := by unfold c;omega
      have a := eq (t-c) (by omega)
      rw [show t-c+c=t by omega] at a
      exact a.symm.trans (ih _ (by omega) (by omega))
  exact all _ (by omega)

private def alphabet : Bound Carry where
  size := 3
  index
    | cold => 0
    | warm => 1
    | hot => 2
  limit a := by cases a <;> decide
  unique a b := by cases a <;> cases b <;> decide

private abbrev Snapshot (w d : Nat) := (Fin w → Bool) × (Fin d → Carry)

private def budget (w d : Nat) : Bound (Snapshot w d) :=
  (Bound.two.vector w).pair (alphabet.vector d)

private theorem vectorSize {α : Type} (b : Bound α) (n : Nat) :
    (b.vector n).size=b.size^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change b.size*(b.vector n).size=_
    rw [ih,Nat.pow_succ,Nat.mul_comm]

private def pack (w d : Nat) (x : Tape) (u : Trace) : Snapshot w d :=
  (fun i => x i.val,fun i => u[i.val]?.getD cold)

private def prev {w d : Nat} (a : Snapshot w d) : Snapshot w d :=
  let u := List.ofFn a.2
  let x : Tape := fun i => if h : i<w then a.1 ⟨i,h⟩ else false
  pack w d (Repeat.unscan u x) (walk u x w)

private theorem previous (w d : Nat) (x : Tape) {u : Trace} (len : u.length=d) :
    prev (pack w d x u)=pack w d (Repeat.unscan u x) (walk u x w) := by
  have g : List.ofFn (pack w d x u).2=u := by
    apply List.ext_getElem (by rw [List.length_ofFn,len])
    intro i hi hu
    rw [List.getElem_ofFn]
    change u[i]?.getD cold=_
    rw [List.getElem?_eq_getElem hu];rfl
  let y : Tape := fun i => if h : i<w then (pack w d x u).1 ⟨i,h⟩ else false
  have e : ∀i<w,y i=x i := fun i hi => by dsimp [y];rw [dif_pos hi];rfl
  unfold prev
  rw [g]
  change pack w d (Repeat.unscan u y) (walk u y w)=_
  rw [Profile.cover e]
  exact Prod.ext (funext fun i => Zero.Cycle.undo e u _ i.isLt) rfl

private theorem block {w d : Nat} {x y : Tape} {u v : Trace}
    (hu : u.length=d) (hv : v.length=d) (e : pack w d x u=pack w d y v) :
    u=v := by
  apply List.ext_getElem (by omega)
  intro i hi hj
  have a := congrFun (congrArg Prod.snd e) ⟨i,by omega⟩
  change u[i]?.getD cold=v[i]?.getD cold at a
  rwa [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at a

/-- One block in reverse chronological order, matching the scan API. -/
def chunk (x : Tape) (n d i : Nat) := trace (steps x (d*i+d)) n d

/-- A finite-width passive loop has no self-consistent delayed copy of
a stream that departs from the clock, even without any restriction on
how the stream was generated. Each extra desired block costs one
additional block of agreement. -/
theorem bound {x : Tape} {n w d k : Nat} {u : Trace}
    (fixed : ∀i<w,Repeat.unscan u (drop x n) i=drop x n i)
    (thru : walk u (drop x n) w=u)
    (first : chunk x (n+w) d 0=u)
    (copy : ∀i<k+2^w*3^d,chunk x (n+w) d (i+1)=chunk x n d i) :
    chunk x n d k=u := by
  have len : u.length=d := first ▸ size _ _ _
  let f (i : Nat) := pack w d (drop (steps x (d*i)) n) (chunk x (n+w) d i)
  have z : f 0=pack w d (drop x n) u := by
    unfold f;rw [first,Nat.mul_zero];rfl
  have h : prev (f 0)=f 0 := by
    rw [z,previous w d _ len,thru]
    exact Prod.ext (funext fun i => fixed _ i.isLt) rfl
  have b : (budget w d).size=2^w*3^d := by
    change (Bound.two.vector w).size*(alphabet.vector d).size=_
    rw [vectorSize,vectorSize];rfl
  have a : ∀i<k+(budget w d).size,prev (f (i+1))=f i := by
    rw [b]
    intro i hi
    unfold f
    rw [copy _ hi,Nat.mul_succ]
    unfold chunk
    rw [previous w d _ (size _ _ _),←Profile.step,steps_add,Repeat.before,Repeat.unpacked]
  have e := rewind (budget w d) f prev k h a
  rw [z] at e
  unfold f at e
  have v : 0<2^w*3^d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [copy _ (by omega)] at e
  exact block (size _ _ _) len e

private theorem across (s : Tape) (t : Trace) (a b : Nat) :
    walk t s (a+b)=walk (walk t s a) (drop s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [←Nat.add_assoc,walk,walk,ih];rfl

private theorem join (s : Tape) (n : Nat) (u v : Trace) :
    walk (u++v) s n=walk u s n ++ walk v (Repeat.unscan u s) n := by
  induction u generalizing s with
  | nil =>
    have e : walk [] s n=[] := by
      induction n with
      | zero => rfl
      | succ n ih => rw [walk,ih];rfl
    rw [e];rfl
  | cons a u ih =>
    rw [List.cons_append,Race.Guard.Stable.head,Race.Guard.Stable.head,ih]
    rfl

private theorem period (s : Tape) (w : List Tile) :
    Repeat.unscan history (tape w s)=tape w (Repeat.unscan history s) ∧
    walk history (tape w s) (span w)=history := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    have e : ∀i<rays a,place a (tape w s) i=(bits a).testBit i :=
      fun _ hi => if_pos hi
    rw [tape,span,passive,ih.1,across,Profile.cover e,(steadyTile a).1,place,place,Rec.tail]
    exact ⟨rfl,ih.2⟩

private theorem periods (s : Tape) (w : List Tile) (g : Nat) :
    Repeat.unscan (stack g) (tape w s)=tape w (Repeat.unscan (stack g) s) ∧
    walk (stack g) (tape w s) (span w)=stack g := by
  have e (u v : Trace) (x : Tape) :
      Repeat.unscan (u++v) x=Repeat.unscan v (Repeat.unscan u x) := by
    induction u generalizing x with
    | nil => rfl
    | cons a u ih => rw [List.cons_append,Repeat.unscan,ih,Repeat.unscan]
  induction g generalizing s with
  | zero =>
    have b : ∀k, walk [] (tape w s) k=[] := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [walk,ih];rfl
    exact ⟨rfl,b _⟩
  | succ g ih =>
    change Repeat.unscan (history++stack g) (tape w s)=tape w (Repeat.unscan (history++stack g) s) ∧
      walk (history++stack g) (tape w s) (span w)=history++stack g
    rw [e,e,join,(period s w).1,(period s w).2,(ih _).1,(ih _).2]
    exact ⟨rfl,rfl⟩

/-- Every word in the five passive tiles satisfies the hypotheses.
A prefix of `k + 2^w * 3^d` delayed copies forces input block `k`. -/
theorem finite {x s : Tape} {n g k : Nat} {w : List Tile} (load : drop x n=tape w s)
    (first : Distance x (n+span w) g)
    (copy : ∀i<k+2^(span w)*3^(12*g),
      chunk x (n+span w) (12*g) (i+1)=chunk x n (12*g) i) :
    chunk x n (12*g) k=stack g := by
  apply bound (copy:=copy)
  · rw [load,(periods _ _ _).1]
    exact early _ _ _
  · rw [load];exact (periods _ _ _).2
  · simpa only [chunk,Nat.mul_zero,Nat.zero_add] using first

/-- Either register orientation must break the delayed copy after a
bounded number of blocks, even if every later trit is unconstrained. -/
theorem escape {x s : Tape} {n g : Nat} {w : List Tile} {b : Bool}
    (load : drop x n=tape w s) (first : Distance x (n+span w) g)
    (positive : 0<g) (mark : Mark x n (register b)) :
    ∃i<2^(span w)*3^(12*g),chunk x (n+span w) (12*g) (i+1)≠chunk x n (12*g) i := by
  apply Classical.byContradiction
  intro e
  have a := finite (k:=0) load first (fun i hi => Classical.byContradiction
    (fun m => e ⟨i,by omega,m⟩))
  have d : Distance x n g := by simpa only [chunk,Nat.mul_zero,Nat.zero_add] using a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤g by omega)
  have v := d.split.1.future
  have e9 {r : Trace} (h : Future x n r) (l : 9≤r.length) :
      trace (steps x 9) n 9=(r.take 9).reverse := by
    have m := Live.split (x:=x) (n:=n) (u:=(r.take 9).reverse) (a:=r.drop 9)
      (by rw [List.reverse_reverse,List.take_append_drop];exact h)
    have z := m.1
    rw [At,List.length_reverse,List.length_take,Nat.min_eq_left l] at z
    exact z
  have m := (e9 v (by decide)).symm.trans (e9 mark.future (by cases b <;> decide))
  have r : ((stack 1).reverse.take 9).reverse≠((register b).take 9).reverse := by
    cases b <;> decide
  exact r m

/-- All-time delayed agreement of two rays on one orbit forces the
clock forever on the input ray. -/
theorem rigid {x s : Tape} {n g : Nat} {w : List Tile} (load : drop x n=tape w s)
    (first : Distance x (n+span w) g)
    (copy : ∀i,chunk x (n+span w) (12*g) (i+1)=chunk x n (12*g) i)
    (k : Nat) : chunk x n (12*g) k=stack g :=
  finite load first (fun i _ => copy i)

end Field.Pair.Prime.Invariant
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
