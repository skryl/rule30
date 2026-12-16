import Rule30.ForwardLoomBraidRelay

/-! Guard checks need only a short prefix of the unknown word. Each
known high last digit protects one extra cell on the next step. -/
namespace Rule30.ForwardLoom.Braid.Relay
open Routing (Op)
open Packet (evolve agree)
open Plan.Packed (join bit join_left join_right update update_bit)
open Watched (Match)

def shrink (x n : Nat) := if x.testBit (n-1) then n-1 else n-2
def width : Nat → Nat → Nat → Nat
  | 0,_,n => n
  | t+1,x,n => width t (update 1 x) (shrink x n)

theorem advance {x y n : Nat} (h : Match x y n) :
    Match (update 1 x) (update 1 y) (shrink x n) := by
  intro i l
  have e (v : Nat) : (update 1 v).testBit i=
      localRule (v.testBit i) (v.testBit (i+1)) (v.testBit (i+2)) := by
    simpa only [bit,Nat.one_mul,Nat.add_zero] using update_bit (L:=1) (i:=i) (j:=0) v
  rw [e x,e y]
  unfold shrink at l
  split at l
  · rename_i t
    rw [h _ (by omega),←h (i+1) (by omega)]
    by_cases a : i+2<n
    · rw [h _ a]
    have z : x.testBit (i+1)=true := by rw [show i+1=n-1 by omega,t]
    simp [z,localRule]
  rw [h _ (by omega),h _ (by omega),h _ (by omega)]

theorem advancing {x y n : Nat} (h : Match x y n) (t : Nat) :
    Match (evolve x t) (evolve y t) (width t x n) := by
  induction t generalizing x y n with
  | zero => exact h
  | succ t ih => exact ih (advance h)

theorem prior {x y n : Nat} (h : Match x y n) (a u : Nat) :
    Match (join 1 u a x) (join 1 u a y) (u+n) := by
  intro i l
  by_cases z : i<u
  · have e (v : Nat) : (join 1 u a v).testBit i=a.testBit i := by
      simpa only [bit,Nat.one_mul,Nat.add_zero] using
        join_left (L:=1) (x:=a) (y:=v) (j:=0) (by decide) z
    rw [e,e]
  have e (v : Nat) : (join 1 u a v).testBit i=v.testBit (i-u) := by
    simpa only [bit,Nat.one_mul,Nat.add_zero] using
      join_right (L:=1) (x:=a) (y:=v) (j:=0) (i:=i) (n:=u) (by omega)
  rw [e,e,h _ (by omega)]

def head (o : Op) (a b : Nat) := join 1 o.extra a (join 1 o.width o.bits b)
def ok (o : Op) (s a b : Nat) :=
  o.guard a b && decide (o.reach≤width o.cut (head o a b) (o.extra+(o.width+s)))

theorem enough (o : Op) (a s : Nat)
    (h : ∀b : Fin (2^s), ok o s a b.val=true) (b : Nat) :
    o.guard a b=true := by
  have f := h ⟨b%2^s,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at f
  obtain ⟨g,l⟩ := f
  have e : Match (b%2^s) b s := fun i u => (Watched.initial b s i u).symm
  have r := advancing (prior (prior e o.bits o.width) a o.extra) o.cut
  have q : agree o.reach (evolve (head o a b) o.cut)
      (evolve (head o a (b%2^s)) o.cut)=true := by
    rw [agree,beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases z : i<o.reach
    · simp only [Nat.testBit_and,Plan.Packed.ones_bit,decide_eq_true z,Bool.and_true]
      exact (r _ (Nat.lt_of_lt_of_le z l)).symm
    simp [Nat.testBit_and,z]
  rw [Op.guard,agree,beq_iff_eq] at g ⊢
  rw [agree,beq_iff_eq] at q
  exact q.trans g

end Rule30.ForwardLoom.Braid.Relay
