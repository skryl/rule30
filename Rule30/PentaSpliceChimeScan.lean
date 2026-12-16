import Rule30.PentaSpliceChimeCheck

/-! No observer clock. Read five sites to determine whether
to stay or move one cell west. Report two wires on one pattern. -/
namespace Rule30.Penta.Splice.Chime
set_option Elab.async false
open Center.Reverse (word)
variable {m : Nat → Row} {v : Nat → Bool × Bool} {s i : Nat}
variable {z : Tape} {x : Row} {d : Bool}

def pointer (m : Nat → Row) : Nat → Int
  | 0 => -9
  | t+1 =>
    let j := pointer m t
    j-↑(stride (word (m t) j 5)).toNat

def read (m : Nat → Row) (t : Nat) : Option (Bool × Bool) :=
  let j := pointer m t
  if flag (word (m t) j 5) then some (m t (j-4),m t (j+9)) else none

/-- The monitor has no access to this specification. -/
def Sync (m : Nat → Row) (v : Nat → Bool × Bool) : Prop :=
  ∀i, (∀s,s<65 →
      let a := word (m (65*i+s)) (seat s-27*↑i) 5
      stride a=motion s ∧ flag a=decide (s=13)) ∧
    (m (65*i+13) (-17-27*↑i),m (65*i+13) (-4-27*↑i))=v i

private theorem sweep (h : Sync m v) (u : pointer m (65*i)= -9-27*↑i) (g : s≤65) :
    pointer m (65*i+s)=seat s-27*↑i := by
  induction s with
  | zero => simpa [seat] using u
  | succ s ih =>
    rw [←Nat.add_assoc,pointer,ih (by omega)]
    simp only [((h i).1 s g).1]
    simp only [seat,steps]
    omega

theorem Sync.track (h : Sync m v) (i : Nat) (g : s≤65) :
    pointer m (65*i+s)=seat s-27*↑i := by
  apply sweep h _ g
  induction i with
  | zero => simp [pointer]
  | succ i ih =>
    rw [Nat.mul_succ,sweep h ih (by decide : 65≤65),show seat 65= -36 by decide]
    omega

theorem Sync.output (h : Sync m v) (i : Nat) (g : s<65) :
    read m (65*i+s)=if s=13 then some (v i) else none := by
  unfold read
  rw [h.track i (Nat.le_of_lt g)]
  simp only [((h i).1 s g).2,decide_eq_true_eq]
  split
  next e =>
    subst s
    rw [show seat 13-27*↑i-4= -17-27*↑i by rw [show seat 13= -13 by decide];omega,
      show seat 13-27*↑i+9= -4-27*↑i by rw [show seat 13= -13 by decide];omega,(h i).2]
  next => rfl

theorem Sync.every (h : Sync m v) (t : Nat) :
    read m t=if t%65=13 then some (v (t/65)) else none := by
  have a := h.output (t/65) (s:=t%65) (by omega)
  rwa [Nat.div_add_mod] at a

def pair (z : Tape) (d : Bool) (i : Nat) :=
  ((z.code i).1,(z.code i).2 || z.stateAt d i)

theorem translated (y : Row) (a j : Int) (n : Nat) :
    word (fun l => y (l-a)) j n=word y (j-a) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [word,word,ih,show j+1-a=j-a+1 by omega]

theorem normal (z : Tape) (d : Bool) : Sync (run (z.begin d)) (pair z d) := by
  intro i
  have h := z.runAt d i
  constructor
  · intro t g
    have q := delimit h g
    have r : run (walk (z.begin d) i) t=fun l => run (z.begin d) (65*i+t) (l-27*↑i) :=
      funext (position _ _ _)
    simp only [Correct,r,translated] at q
    exact q
  obtain ⟨a,b,_⟩ := causal h.read
  rw [position] at a b
  exact Prod.ext b a

theorem physical {n r : Nat} (h : z.repeats n r) (f : List Bool → Bool) (w : List Bool)
    (t : Nat) :
    read (run ((z.compile n r f).row w)) t=
      if t%65=13 then some (pair z (f w) (t/65)) else none := by
  rw [h.built]
  exact (normal z (f w)).every t

end Rule30.Penta.Splice.Chime
