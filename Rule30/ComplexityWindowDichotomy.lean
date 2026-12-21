import Rule30.ComplexityWindowTransport
import Rule30.ComplexityWindowRange

/-!
For a fixed width and time, one long input with a long output forces
every pair of responses on a common incoming bit to be translations.
The long witness may use a different bit. The first w installed bits
must be independent of the continuation, and each response must return
that continuation. No restriction on the prehistory is needed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Field.Lift.Window
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {pack : Tape → Tape} {w d n i j k l p m : Nat} {x s : Tape} {a b c u v : Bool}

theorem Commutes.delayed (h : Commutes pack) (low : Responds pack w d l a p c)
    (hn : 2≤n) (r : Running x n (i+l) a) (e : drop x n=pack s) :
    Running (steps (steps x d) (12*i)) (n+w) p c ∧
    drop (steps (steps x d) (12*i)) (n+w)=fillTrace (stack i) s := by
  have stock : drop (steps x (12*i)) n=pack (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=stack i from r.pulses.split.1,e,h]
  have z := low hn r.delay stock
  rw [←steps_add,Nat.add_comm (12*i),steps_add] at z
  exact z

theorem Commutes.translate (h : Commutes pack) (g : Independent pack w)
    (low : Responds pack w d l a p c) (high : Responds pack w d (i+l) a m b) :
    m=i+p ∧ b=c := by
  obtain ⟨r,e⟩ := Machine.Fixed.launch (i+l) a (pack History.clear)
  let n := 16+56*(i+l)
  let x := Machine.Fixed.load (i+l) a (pack History.clear)
  have hn : 2≤n := by dsimp [n];omega
  have pulses : Distance (steps x d) (n+w) i := by
    apply History.faithful
    intro s
    let y := Rec.concat x n (pack s)
    have eq : ∀q<n+w,x q=y q := by
      intro q z
      by_cases t : q<n
      · exact (if_pos t).symm
      obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤q)
      change drop x n q=drop y n q
      rw [show drop x n=pack History.clear from e,show drop y n=pack s from Rec.tail _ _ _]
      exact g _ _ _ (by omega)
    have u := Machine.Fixed.localState hn r (y:=y) (fun q z => eq q (by omega))
    have f : drop y n=pack s := Rec.tail _ _ _
    have z := (h.delayed low hn u f).2
    rw [Repeat.before,(high hn u f).2,←trace_eq (by omega) (Machine.Fixed.tickSame eq d)] at z
    exact z
  exact Machine.Fixed.unique (by omega) (high hn r e).1
    (extendRun pulses (h.delayed low hn r e).1)

theorem longResponse (g : Independent pack w) (ref : Responds pack w d k u j v)
    (input : d+(47*w+22)≤12*k) (output : 47*w+22≤12*j)
    (low : Responds pack w d l a p c) (high : Responds pack w d (i+l) a m b) :
    m=i+p ∧ b=c :=
  (commuting g ref input output).translate g low high

theorem cap (g : Independent pack w)
    (low : Responds pack w d l a p c) (high : Responds pack w d (i+l) a m b)
    (diff : m≠i+p ∨ b≠c) (ref : Responds pack w d k u j v)
    (input : d+(47*w+22)≤12*k) : 12*j<47*w+22 := by
  apply Nat.lt_of_not_ge
  intro output
  obtain ⟨y,z⟩ := longResponse g ref input output low high
  exact diff.elim (fun h => h y) (fun h => h z)

/-- A total response table with an unbounded output count must add
a constant to every input and emit a fixed bit. A single unbounded
column suffices even to constrain the other column. -/
def Unbounded (pack : Tape → Tape) (w d : Nat) :=
  ∀r,∃k j u v,r≤k ∧ r≤j ∧ Responds pack w d k u j v

theorem dichotomy (g : Independent pack w) (z : Unbounded pack w d)
    {f : Nat → Nat} {q : Nat → Bool}
    (table : ∀i,Responds pack w d i a (f i) (q i)) (i : Nat) :
    f i=i+f 0 ∧ q i=q 0 := by
  obtain ⟨k,j,_,_,lk,lj,ref⟩ := z (d+(47*w+22))
  exact longResponse (i:=i) g ref (by omega) (by omega) (table 0) (table i)


private theorem initialBound (f : Nat → Nat) (k : Nat) : ∃r,∀i<k,f i≤r := by
  induction k with
  | zero => exact ⟨0,by omega⟩
  | succ k ih =>
    obtain ⟨r,l⟩ := ih
    refine ⟨max r (f k),?_⟩
    intro i h
    by_cases u : i<k
    · exact Nat.le_trans (l _ u) (Nat.le_max_left _ _)
    rw [show i=k by omega]
    exact Nat.le_max_right _ _

theorem largeOutputs {f : Nat → Nat} {q : Nat → Bool}
    (table : ∀i,Responds pack w d i a (f i) (q i)) (unb : ¬∃r,∀i,f i≤r) :
    Unbounded pack w d := by
  intro r
  obtain ⟨b,h⟩ := initialBound f r
  apply Classical.byContradiction
  intro ne
  apply unb
  refine ⟨max b r,?_⟩
  intro k
  apply Nat.le_of_not_gt
  intro hk
  apply ne
  refine ⟨k,f k,a,q k,?_,by omega,table k⟩
  apply Nat.le_of_not_lt
  exact fun l => Nat.not_lt_of_le (Nat.le_trans (h k l) (Nat.le_max_left _ _)) hk

/-- Characterization of unbounded output behavior on any one column. -/
theorem classify (g : Independent pack w) {f : Nat → Nat} {q : Nat → Bool}
    (table : ∀i,Responds pack w d i a (f i) (q i)) :
    (∃r,∀i,f i≤r) ∨ (∀i,f i=i+f 0 ∧ q i=q 0) := by
  by_cases e : ∃r,∀i,f i≤r
  · exact .inl e
  exact .inr (dichotomy g (largeOutputs table e) table)

end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
