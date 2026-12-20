import Rule30.HiddenFollowPairLaunch

/-!
Period-17 plates that carry the same incoming and outgoing pulse
with different widths and durations. The transition proof checks
all admissible eastern seam cylinders, including arbitrary continuations.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Rate
open HiddenTile HiddenFollow.Pair
open Ruler (frame)

/-- The faster plate can need 243 distinct cylinders and 630 tree nodes
in one layer. Use nine-bit branch codes and ten-bit start positions. -/
structure Fan where
  count : Nat
  bits : Nat
  low : Nat
  data : Nat
  proofs : Nat

namespace Fan

def chunk (s : Fan) (i : Nat) := s.data >>> (41*i)
def pos (s : Fan) (i : Nat) := s.chunk i % 1024
def width (s : Fan) (i : Nat) := s.bits+((s.chunk i >>> 10)%32)
def value (s : Fan) (i : Nat) := s.low+(((s.chunk i >>> 15)%2^26) <<< s.bits)
def On (s : Fan) (x : Row) (j : Int) :=
  ∃i<s.count,Strip x j (s.width i) (s.value i)

def leaf (s : Fan) (i k p : Nat) :=
  decide (i<s.count ∧ s.width i+2≤k ∧ (tick p)%2^(s.width i)=s.value i)

def follow (s : Fan) (tree : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, a, k, p =>
    let b := (tree >>> (9*a))%512
    if b<256 then s.leaf b k p else
      s.follow tree fuel (a+1) (k+1) (p%2^k) &&
      s.follow tree fuel (a+(b-256)) (k+1) (2^k+p%2^k)

theorem sound {s : Fan} {tree fuel a k p t : Nat} {x : Row} {j : Int}
    (ok : s.follow tree fuel a k p=true) (h : Strip (frame x t) j k p) :
    s.On (frame x (t+1)) j := by
  induction fuel generalizing a k p with
  | zero => simp [follow] at ok
  | succ fuel ih =>
    rw [follow] at ok
    split at ok
    · rw [leaf,decide_eq_true_eq] at ok
      exact ⟨_,ok.1,h.next.trim (by have := ok.2.1;omega) ok.2.2⟩
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    exact h.branch.elim (ih u) (ih v)

def test (s r : Fan) (t i : Nat) : Bool :=
  decide (2≤s.width i ∧ s.value i%4=clock false t%4) &&
  r.follow s.proofs 24 (s.pos i) (s.width i) (s.value i)

def check (s r : Fan) (t : Nat) := (List.range s.count).all (s.test r t)

end Fan

def Chart (n v d : Nat) (T : Nat → Fan) :=
  Cycle n v ∧ d%17=0 ∧
  (∀i : Fin Relay.seam.count, i.val<(T 0).count ∧
    (T 0).width i.val=n+Relay.seam.width i.val ∧
    (T 0).value i.val=2^n*Relay.seam.value i.val+v) ∧
  (∀t : Fin d, (T t.val).check (T (t.val+1)) t.val=true) ∧
  (∀i : Fin (T d).count, i.val<Relay.seam.count ∧
    (T d).width i.val=Relay.seam.width i.val ∧
    (T d).value i.val=Relay.seam.value i.val)

theorem Chart.carry {n v d : Nat} {T : Nat → Fan} (h : Chart n v d T) : Pass n v d := by
  obtain ⟨c,r,a,b,e⟩ := h
  refine ⟨c,?_⟩
  intro x j s q
  have play (i : Nat) (l : i≤d) : (T i).On (frame x i) j := by
    induction i with
    | zero =>
      rw [Ruler.origin]
      obtain ⟨i,l,w⟩ := q
      have u := Pace.join (j:=j+↑n) (l:=n) (by rwa [Int.add_sub_cancel]) w c.initial
      obtain ⟨k,y,z⟩ := a ⟨i,l⟩
      dsimp only at k y z
      rw [Int.add_sub_cancel,←y,←z] at u
      exact ⟨i,k,u⟩
    | succ t ih =>
      obtain ⟨i,z,w⟩ := ih (by omega)
      have v := List.all_eq_true.mp (b ⟨t,l⟩) _ (List.mem_range.mpr z)
      rw [Fan.test,Bool.and_eq_true] at v
      exact Fan.sound v.2 w
  refine ⟨?_,?_,r⟩
  · intro t l
    obtain ⟨i,z,w⟩ := play t (by omega)
    have v := List.all_eq_true.mp (b ⟨t,l⟩) _ (List.mem_range.mpr z)
    rw [Fan.test,Bool.and_eq_true,decide_eq_true_eq] at v
    exact w.trim v.1.1 v.1.2
  obtain ⟨i,z,w⟩ := play d (by omega)
  obtain ⟨k,y,u⟩ := e ⟨i,z⟩
  dsimp only at k y u
  rw [y,u] at w
  exact ⟨i,k,w⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Rate
