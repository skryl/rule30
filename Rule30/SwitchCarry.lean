import Rule30.SwitchRewrite

/-!
On a subalphabet the twice-written value is exactly the newly
computed selector. Its XOR with a program bit is the next input.
A single replacement after the second write changes every later
address and every later twice-written value, with both old targets
and all future instructions unchanged.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)

def Carries (p : Card) := p.d=p.c ∧ side p p.c=true

def command (c m : Bool) : Card := ⟨true,true,c,c,!m⟩

theorem carry_command (c m : Bool) : Carries (command c m) := by
  cases c <;> exact ⟨rfl,rfl⟩

theorem carry_idle : Carries idle := ⟨rfl,rfl⟩

structure Link (p : Card) (x : Bool) : Prop where
  complementary : bank p x=(!select p x)
  nonzero : (bank p x || select p x || side p x)=true
  second : rewritten (bank p x) (select p x) (side p x)=select p x
  output : act p x=(select p x ^^ !p.e)
  replaced : ∀ u, updated (bank p x) (select p x) (side p x) p.e u=(u ^^ !p.e)

theorem Carries.link {p : Card} (h : Carries p) (x : Bool) : Link p x := by
  rcases p with ⟨a,b,c,d,e⟩
  simp only [Carries,side] at h
  obtain ⟨rfl,h⟩ := h
  constructor <;> decide +revert +kernel

def value (p : Program) (x : Bool) (k : Nat) := select (p k) (eval p x k)

def post (p : Program) (x : Bool) (k : Nat) (u : Bool) :=
  rewire (middle p x k) (ray k) u

theorem second_write (p : Program) (x : Bool) (k : Nat) (h : Carries (p k)) :
    right (row p x) (16*k+12) (ray k-18)=value p x k := by
  have a := (execute p x k).rewrite
  rw [← Ground.add] at a
  exact a.trans (h.link _).second

theorem no_change (p : Program) (x : Bool) (k : Nat) (h : Carries (p k)) :
    post p x k (value p x k)=right (row p x) (16*k+12) := by
  funext j
  rw [post,rewire,middle,← Ground.add,show 16*k+11+1=16*k+12 by omega,Forward.put]
  split
  · rename_i e;rw [e,second_write p x k h]
  rfl

theorem post_value (p : Program) (x : Bool) (k : Nat) (u : Bool) :
    post p x k u (ray k-18)=u := by
  simp [post,rewire,Forward.put]

theorem resumed (p : Program) (x : Bool) (k : Nat) (h : Carries (p k)) (u : Bool) :
    Ready (right (post p x k u) 4) (ray (k+1))
      (u ^^ !(p k).e) (material p (k+1)) := by
  have w := (present p x k).rewritten (h.link _).nonzero u
  rwa [(h.link _).replaced,show ray k-24=ray (k+1) by unfold ray;omega] at w

def Trail (p : Program) (k : Nat) := ∀ j, k≤j → Carries (p j)

variable {p : Program} {k : Nat}

theorem carried (h : Trail p k) (x u : Bool) (n : Nat) :
    later p (k+1) (u ^^ !(p k).e) n =
      (eval p x (k+1+n) ^^ (u ^^ value p x k)) := by
  induction n with
  | zero =>
    rw [later,Nat.add_zero,eval,((h k (by omega)).link _).output]
    unfold value
    simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
  | succ n ih =>
    have a := h (k+1+n) (by omega)
    rw [later,ih,← Nat.add_assoc,eval,(a.link _).output,(a.link _).output]
    simp [select,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem later_effects (h : Trail p k) (x u : Bool) (n : Nat) :
    Effect (right (post p x k u) (4+16*n)) (ray (k+1+n)) (p (k+1+n))
      (eval p x (k+1+n) ^^ (u ^^ value p x k)) := by
  have w := (resumed p x k (h _ (by omega)) u).runs n
  rwa [← Ground.add,carried h x u n,
       show ray (k+1)-24*(n:Int)=ray (k+1+n) by unfold ray;omega] at w

theorem propagates (h : Trail p k) (x u : Bool) (n : Nat) :
    right (post p x k u) (16*n) (ray (k+n)-18)=
      (value p x (k+n) ^^ (u ^^ value p x k)) := by
  cases n with
  | zero =>
    simp [right,run,post_value,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
  | succ n =>
    have w := (later_effects h x u n).rewrite
    rw [← Ground.add,show 4+16*n+12=16*(n+1) by omega,
      show k+1+n=k+(n+1) by omega] at w
    rw [w,← show ∀ a b z, rewritten a b z=(a ^^ (b || z)) from fun _ _ _ => rfl,
      ((h (k+(n+1)) (by omega)).link _).second]
    simp only [value,select,Bool.xor_assoc]

theorem flipped (h : Trail p k) (x : Bool) (n : Nat) :
    right (post p x k (!value p x k)) (16*n) (ray (k+n)-18)=(!value p x (k+n)) := by
  rw [propagates h]
  cases value p x k <;> cases value p x (k+n) <;> rfl

end Rule30.Switch
