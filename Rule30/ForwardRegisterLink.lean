import Rule30.ForwardRegisterVisit

/-!
The last marker of one board is the first of the next. Each
subsequence of source visits taken once per lower cycle yields a
changing answer. Use a fixed delay of the appropriate polarity to
make this actual answer the receiver's first input at every visit.
The single-site experiment tests the carried bit itself.
-/
namespace Rule30.ForwardRegister
open RingScan
open ForwardWall (flipSite)
open Ruler.Tapped.Flow (Digital Bits)

def date (b : Board) (a j : Nat) := b.P*j+a

structure Link (x : Tape) (b c : Board) (a d g h : Nat) : Prop where
  left : Clock b g
  right : Clock c h
  first : b.x=steps x a
  second : c.x=steps x d
  early : a+g<b.P
  late : d+h<c.P
  site : c.s (c.i+0)=b.u
  ratio : c.P=b.P*2^b.n

def delay (b c : Board) (r : Nat) := if b.flow r b.n=c.flow 0 0 then 4 else 5
def previous (b c : Board) (r k : Nat) := r+2^b.n*(k+delay b c r)

private theorem toggle {f : Bits} (e : Digital f) (j r t : Nat) :
    f (r+2^j*(t+1)) j=(!f (r+2^j*t) j) := by
  rw [Nat.mul_succ,←Nat.add_assoc,e]

private theorem twice {f : Bits} (e : Digital f) (j r t : Nat) :
    f (r+2^j*(t+2)) j=f (r+2^j*t) j := by
  rw [toggle e j r (t+1),toggle e,Bool.not_not]

private theorem eight {f : Bits} (e : Digital f) : f 8 0=f 0 0 := by
  have t (n) := twice e 0 0 n
  simpa using (t 6).trans ((t 4).trans ((t 2).trans (t 0)))

namespace Link
variable {x : Tape} {b c : Board} {a d g h r : Nat}

theorem alignment (p : Link x b c a d g h) (r k : Nat) :
    b.flow (previous b c r k) b.n=c.flow (k+8) 0 := by
  have l := p.left.valid.digital
  have s := p.right.valid.digital
  induction k with
  | zero =>
    rw [Nat.zero_add,eight s,previous,Nat.zero_add,delay]
    split
    · rename_i e
      rw [twice l b.n r 2,twice l b.n r 0,Nat.mul_zero,Nat.add_zero,e]
    rename_i e
    rw [toggle l b.n r 4,twice l b.n r 2,twice l b.n r 0,Nat.mul_zero,Nat.add_zero]
    exact (show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ e
  | succ k ih =>
    have z : c.flow (k+1+8) 0=(!c.flow (k+8) 0) := by
      rw [show k+1+8=k+8+1 by omega];exact s 0 _
    rw [z,←ih,previous,previous,show k+1+delay b c r=k+delay b c r+1 by omega,
      toggle l]

theorem handoff (p : Link x b c a d g h) (pos : 0<c.n) (r k : Nat) :
    b.origin (previous b c r k) b.u=c.load h (k+8) b.u := by
  have w := (p.right.returned (k+8)).1 0 pos
  have e : b.origin (previous b c r k) b.u=c.origin (k+8) (c.s (c.i+0)) :=
    p.alignment r k
  rw [Board.low,Board.low,p.site] at w
  rw [p.site] at e
  exact e.trans w.symm

theorem starts (b c : Board) (r k : Nat) : 4≤previous b c r k := by
  have a := Nat.mul_le_mul_right (k+delay b c r) (Nat.two_pow_pos b.n)
  rw [Nat.one_mul] at a
  have z : 4≤delay b c r := by rw [delay];split <;> decide
  unfold previous
  omega

theorem chronology (p : Link x b c a d g h) (u : r<2^b.n) (k : Nat) :
    date b a (previous b c r k)+g+c.P<date c d (k+8)+h := by
  have l := p.early
  have w := Nat.mul_le_mul_left b.P (Nat.succ_le_of_lt u)
  rw [Nat.mul_succ,←p.ratio] at w
  have z : delay b c r≤5 := by rw [delay];split <;> decide
  have e := Nat.mul_le_mul_left c.P (show k+delay b c r+2≤k+8 by omega)
  rw [Nat.mul_add c.P (k+delay b c r) 2,Nat.mul_two] at e
  rw [date,previous,Nat.mul_add b.P,←Nat.mul_assoc,←p.ratio,date]
  omega

theorem physical (p : Link x b c a d g h) (pos : 0<c.n) (u : r<2^b.n) (k : Nat) :
    let t := date b a (previous b c r k)
    let s := date c d (k+8)+h
    let z := steps x t
    t+g+c.P<s ∧ z b.u=steps x s b.u ∧
    steps (flipSite z b.u) (s-t) b.u=(!steps x s b.u) := by
  have l := p.chronology u k
  have m : steps x (date b a (previous b c r k))=b.origin (previous b c r k) := by
    rw [date,Nat.add_comm,steps_add,Board.origin,ForwardQuarter.visit,p.first]
  have n : steps x (date c d (k+8)+h)=c.load h (k+8) := by
    rw [steps_add,date,Nat.add_comm,steps_add,Board.load,Board.origin,ForwardQuarter.visit,p.second]
  have t := p.left.valid.base
  refine ⟨l,by rw [m,n,p.handoff pos],?_⟩
  rw [(ForwardQuarter.edited _ (show 2≤b.u by omega)).2.2.2,←steps_add,
    Nat.add_sub_of_le (by omega)]

/-- Ordinary visits on one run. The incoming answer reverses, all
other designated inputs and the old target agree, and the outgoing
answer reverses. The intervening cells need not agree. -/
theorem uses (p : Link x b c a d g h) (pos : 0<c.n) (r : Nat) (v : Bool) (limit : Nat) :
    ∃ k l, limit≤k ∧ limit≤l ∧
      b.origin (previous b c r l) b.u=(!b.origin (previous b c r k) b.u) ∧
      (∀ j, 0<j → j<c.n →
        c.low (c.load h (l+8)) j=c.low (c.load h (k+8)) j) ∧
      c.load h (k+8) c.u=v ∧ c.load h (l+8) c.u=v ∧
      c.origin (l+8+1) c.u=(!c.origin (k+8+1) c.u) := by
  obtain ⟨w,e⟩ := p.right.sensitive pos v
  let k := c.slot w v (limit+8)-8
  let l := c.slot (Transit.Integrals.flip w 0) v (limit+8)-8
  have u := c.late w v (limit+8)
  have t := c.late (Transit.Integrals.flip w 0) v (limit+8)
  have f : c.slot w v (limit+8)=k+8 := by unfold k;omega
  have j : c.slot (Transit.Integrals.flip w 0) v (limit+8)=l+8 := by unfold l;omega
  have a := e (limit+8)
  dsimp only at a
  rw [f,j] at a
  obtain ⟨q,s,m⟩ := a
  refine ⟨k,l,by omega,by omega,?_,?_,q.2.1,s.2.1,m⟩
  · have z := s.1 0 pos
    have c0 := q.1 0 pos
    rw [Board.low,p.site] at z c0
    rw [p.handoff pos,p.handoff pos,z,c0]
    rfl
  intro i lo hi
  rw [s.1 i hi,q.1 i hi,Transit.Integrals.flip,if_neg (by omega)]

end Link
end Rule30.ForwardRegister
