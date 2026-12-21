import Rule30.ComplexityWindowOverlap
import Rule30.ComplexityWindowRigidity

/-!
If a sensor accepts a sufficiently long count and returns enough of
it at a fixed time on arbitrary continuations, its installation
commutes with every full Q pulse. No preparation clock is prescribed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Field.Lift.Window
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {pack : Tape → Tape} {x y s : Tape} {w m n d i j : Nat} {a b : Bool}

/-- Only the first w cells are fixed. What follows them may be an
arbitrary function of the continuation. -/
def Independent (pack : Tape → Tape) (w : Nat) :=
  ∀s t i,i<w → pack s i=pack t i

def Commutes (pack : Tape → Tape) :=
  ∀i s,fillTrace (stack i) (pack s)=pack (fillTrace (stack i) s)

theorem sameClock (h : Distance x n i) (f : Distance y m j)
    (l : d≤12*i) (r : d≤12*j) :
    trace (steps x d) n d=trace (steps y d) m d := by
  let k := min i j
  have split {z : Tape} {p u : Nat} (g : Distance z p u) (hk : k≤u) :
      Distance z p k := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
    exact g.split.1
  have same : trace (steps x (12*k)) n (12*k)=trace (steps y (12*k)) m (12*k) :=
    Eq.trans (show trace _ _ _=stack k from split h (Nat.min_le_left _ _))
      (show trace _ _ _=stack k from split f (Nat.min_le_right _ _)).symm
  obtain ⟨v,z⟩ := Nat.exists_eq_add_of_le (show d≤12*k by dsimp [k];omega)
  rw [z,steps_add,steps_add,Nat.add_comm d,Profile.join,Profile.join,reverse_cancel,reverse_cancel] at same
  exact (List.append_inj same ((Profile.size _ _ _).trans (Profile.size _ _ _).symm)).2

theorem transport (h : Distance x n i) (f : Distance y m j)
    (l : d≤12*i) (r : d≤12*j)
    (z : ∀q<w,drop x n q=drop y m q)
    (t : drop (steps x d) (n+w)=drop (steps y d) (m+w)) :
    drop x n=drop y m := by
  have same := sameClock h f l r
  have u : trace (steps x d) (n+w) d=trace (steps y d) (m+w) d := by
    rw [Profile.step,Profile.step,Repeat.before,Repeat.before,same]
    exact Profile.cover (fillLocalMany z _) _
  rw [Repeat.before,Repeat.before,u] at t
  have v := congrArg (Repeat.unscan (trace (steps y d) (m+w) d)) t
  rw [Repeat.unpacked,Repeat.unpacked,Rec.split,Rec.split] at v
  funext q
  by_cases a : q<w
  · exact z _ a
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (by omega : w≤q)
  exact congrFun v p

theorem onePulse (g : Independent pack w) (long : Responds pack w d (1+i) a (1+j) b)
    (l : d+(47*w+22)≤12*(1+i)) (r : 47*w+22≤12*(1+j)) (s : Tape) :
    fillTrace (stack 1) (pack s)=pack (fillTrace (stack 1) s) := by
  let t := fillTrace (stack 1) s
  obtain ⟨u,e⟩ := Machine.Fixed.launch (1+i) a (pack s)
  obtain ⟨v,f⟩ := Machine.Fixed.launch (1+i) a (pack t)
  obtain ⟨h,tail⟩ := long (by omega) u e
  have p := overlap u.pulses h.pulses l r
  rw [e] at p
  have first : drop (steps (Machine.Fixed.load (1+i) a (pack s)) (12*1)) (16+56*(1+i))=
      fillTrace (stack 1) (pack s) := by
    rw [Repeat.before,show trace _ _ _=stack 1 from u.pulses.split.1,e]
  rw [←first,←f]
  apply transport (w:=w) (d:=d) u.delay.pulses v.pulses (by omega) (by omega)
  · intro q hq
    rw [first,f,←fillLocalMany p (stack 1) q hq,reserve,Repeat.packed,g s t q hq]
  rw [←steps_add,Nat.add_comm (12*1),steps_add,(long (by omega) v f).2,
      Repeat.before,show trace _ _ _=stack 1 from h.pulses.split.1,tail]

theorem commuting (g : Independent pack w) (long : Responds pack w d i a j b)
    (l : d+(47*w+22)≤12*i) (r : 47*w+22≤12*j) : Commutes pack := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1≤i)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1≤j)
  intro k s
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_comm k,show stack (1+k)=stack 1++stack k from append_train _ _ _,
      fill_append,fill_append,ih,onePulse g long l r]

end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
