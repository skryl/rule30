import Rule30.BobbinLogicTailPrimeEpochReleaseSign

/-!
Expose a wire and target at any two consecutive sites strictly after
a chosen digit. Both are literal initial cells. Their subsequent
values have coefficient one in their own literals at every date.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

variable {s v : Tape} {n i k : Nat} {b d y : Bool}

def attach (s : Tape) (n : Nat) (d y : Bool) (v : Tape) : Tape := fun j =>
  if j≤n then s j else if j=n+1 then d else if j=n+2 then y else v (j-(n+3))

theorem placed (s : Tape) (n : Nat) (d y : Bool) (v : Tape) :
    let x := attach s n d y v
    Same (n+1) x s ∧ x (n+1)=d ∧ x (n+2)=y ∧ drop x (n+3)=v := by
  refine ⟨fun j l => if_pos (by omega),?_,?_,?_⟩
  · rw [attach,if_neg (by omega),if_pos rfl]
  · rw [attach,if_neg (by omega),if_neg (by omega),if_pos rfl]
  funext j
  rw [drop,attach,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    show n+3+j-(n+3)=j by omega]

def continued (q : Trace) (i : Nat) (b : Bool) (s : Tape) := fillTrace q (result i b s)
def script (q : Trace) (i : Nat) (b : Bool) :=
  q ++ ((gap b).reverse ++ (Twin.train body [] (i+8) ++ prep))

theorem script_ok (q : Trace) (i : Nat) (b : Bool) (s : Tape) :
    continued q i b s=fillTrace (script q i b) s := by
  rw [script,fill_append,fill_append,fill_append];rfl

def line (q : Trace) (s : Tape) (n i : Nat) (b : Bool) :=
  continued q i b (attach s n false false Switch.zero) (n+1)
def mask (q : Trace) (s : Tape) (n i : Nat) (b d : Bool) :=
  continued q i b (attach s n d false Switch.zero) (n+2)

theorem literals (q : Trace) (s : Tape) (n i : Nat) (b d y : Bool) (v : Tape) :
    let f := continued q i b (attach s n d y v)
    f n=continued q i b s n ∧
    f (n+1)=(d ^^ line q s n i b) ∧
    f (n+2)=(y ^^ mask q s n i b d) := by
  have u := placed s n d y v
  have w := placed s n false false Switch.zero
  have z := placed s n d false Switch.zero
  have p : Same (n+2) (attach s n d y v) (attach s n d false Switch.zero) := by
    intro j l
    by_cases g : j<n+1
    · exact (u.1.trans z.1.symm) _ g
    rw [show j=n+1 by omega,u.2.1,z.2.1]
  have a := Machine.Fixed.delta (script q i b) (u.1.trans w.1.symm)
  have t := Machine.Fixed.delta (script q i b) p
  rw [u.2.1,w.2.1] at a
  rw [u.2.2.1,z.2.2.1] at t
  have e : ∀x g h : Bool, (x ^^ g)=(h ^^ false) → x=(h ^^ g) := by decide
  dsimp only [line,mask]
  simp only [script_ok]
  exact ⟨fillLocalMany u.1 _ n (by omega),e _ _ _ a,e _ _ _ t⟩

def branch (i k : Nat) (u : Bool) := i+(if u then 2^k else 0)

def read (n : Nat) (e : Bool) (s : Tape) :=
  if e then s (n+2) ^^ (s (n+1) || s n) else s (n+2)

theorem Hit.control (h : Hit s k n) (q : Trace) (i : Nat) (b : Bool) :
    ∃e a p c : Bool,∀u d y v,
      read n e (continued q (branch i k u) b (attach s n d y v))=
      (y ^^ signed a p c u d) := by
  let x := fun u => continued q (branch i k u) b s n
  let w := fun u => line q s n (branch i k u) b
  let f := fun u => mask q s n (branch i k u) b
  have g : x true≠x false := ((h.mark i b).advance q).2
  obtain ⟨e,a,p,c,t⟩ := choose x w f g
  refine ⟨e,a,p,c,fun u d y v => ?_⟩
  obtain ⟨z,l,r⟩ := literals q s n (branch i k u) b d y v
  rw [read,z,l,r,←t u d]
  cases e
  · rfl
  exact Bool.xor_assoc _ _ _

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
