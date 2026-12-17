import Rule30.HiddenBeaconWord

/-!
A finite launch check with an unrestricted eastern continuation.
A record supplies the number of rays to move west, the number of ticks,
and the index of a known travelling prefix.  Verification replays
every tick and checks the low pair of the moving strip each time.
-/
namespace Rule30.HiddenBeacon
open HiddenTile
open Ruler (frame)

/-- A low bit at site s and optionally a second one at s+2 in the
difference from the reference field. No restriction from s+366 on. -/
def Pulse (x : Row) (s : Int) (p k v : Nat) : Prop :=
  ∀ i < s+366, x i = (lane false p (i-s+k) ^^
    (if i < s then false else v.testBit (i-s).toNat))

def copy (p : Nat) := clock false p * ((2^780-1)/(2^26-1))
def changed (p v d : Nat) := copy p ^^^ (v <<< d)

theorem repeating : ∀ p : Fin 17, copy p.val % 2^26=clock false p.val ∧
    copy p.val >>> 26=copy p.val % 2^754 := by
  decide +kernel

set_option exponentiation.threshold 780 in
theorem copies {p : Nat} (u : p<17) (i : Nat) (v : i<780) :
    (copy p).testBit i = (clock false p).testBit (i%26) := by
  have ⟨lo,hi⟩ := repeating ⟨p,u⟩
  dsimp only at lo hi
  by_cases a : i<26
  · rw [←lo,Nat.mod_eq_of_lt a,Nat.testBit_mod_two_pow]
    simp [a]
  · have q := congrArg (fun n : Nat => n.testBit (i-26)) hi
    dsimp only at q
    rw [Nat.testBit_shiftRight,show 26+(i-26)=i by omega,Nat.testBit_mod_two_pow,
      decide_eq_true (show i-26<754 by omega),Bool.true_and] at q
    rw [q,copies u (i-26) (by omega),show (i-26)%26=i%26 by omega]
termination_by i

theorem entrance {x : Row} {s : Int} {p k v d m : Nat}
    (h : Pulse x s p k v) (small : p<17) (e : d%26=k) (l : d≤380)
    (len : m≤d+366) :
    Fresh x (s-d) p ∧ Strip x (s-d) m (changed p v d) := by
  constructor
  · intro i hi
    rw [h _ (by omega),if_pos (show i<s by omega),Bool.xor_false,lane,lane,
      show (i-s+↑k)%26=(i-(s-↑d))%26 by omega]
  · intro i hi
    have c : (copy p).testBit i = (clock false p).testBit (i%26) :=
      copies small i (by omega)
    rw [h _ (by omega),changed,Nat.testBit_xor,c,Nat.testBit_shiftLeft,lane,
      show ((s-↑d+↑i-s+↑k)%26).toNat=i%26 by omega]
    by_cases a : i<d
    · simp [show ¬d≤i by omega,show s-↑d+↑i<s by omega]
    · simp [show d≤i by omega,show ¬s-↑d+↑i<s by omega,show (s-↑d+↑i-s).toNat=i-d by omega]

def verify (i : Nat) : Nat → Nat → Nat → Bool
  | 0, p, z => decide (p%17=0 ∧ i<(stage 68).count ∧
      z%2^((stage 68).width i)=(stage 68).value i)
  | t+1, p, z => decide (z%4=clock false p%4) && verify i t (p+1) (tick z)

theorem sound {x : Row} {j : Int} {i t p z : Nat} (a : verify i t p z=true)
    (f : Fresh x j p) (g : Strip x j ((stage 68).width i+2*t) z) :
    Ready (frame x t) j := by
  induction t generalizing x p z with
  | zero =>
    simp only [verify, decide_eq_true_eq] at a
    rw [Ruler.origin]
    refine ⟨?_,i,a.2.1,g.trim (by omega) a.2.2⟩
    intro b hb
    rw [f _ hb,lane,lane,clock,clock,a.1]
  | succ t ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at a
    have headroom : 2≤(stage 68).width i+2*(t+1) := by omega
    have pair := f.pair g headroom a.1
    have next : Fresh (frame x 1) j (p+1) := by
      intro b hb
      rw [advance,Ruler.origin,lane_next,pair b (by omega),pair (b+1) (by omega),
        pair (b+2) (by omega),show b+1-j=b-j+1 by omega,show b+2-j=b-j+2 by omega]
    rw [Nat.add_comm,Ruler.add]
    apply ih a.2 next
    have q : Strip (frame x 0) j ((stage 68).width i+2*(t+1)) z := by
      rw [Ruler.origin]
      exact g
    have r := q.next
    rw [show (stage 68).width i+2*(t+1)-2=(stage 68).width i+2*t by omega] at r
    exact r

def Valid (p k v d t i : Nat) : Prop :=
  d%26=k ∧ d≤380 ∧ (stage 68).width i+2*t≤d+366 ∧ d≤t+46 ∧
  68*d≤78*t+1250 ∧ 78*t≤68*d+2970 ∧ verify i t p (changed p v d)=true

instance (p k v d t i : Nat) : Decidable (Valid p k v d t i) := by
  unfold Valid
  infer_instance

theorem launched {x : Row} {s : Int} {p k v d t i : Nat} (h : Pulse x s p k v)
    (small : p<17) (pos : 53≤s) (ok : Valid p k v d t i) :
    ∃ u : Nat, Alarm (run x u) ∧
      68*s-1770 ≤ 10*(u:Int) ∧ 10*(u:Int) ≤ 68*s+3418 := by
  obtain ⟨e,l,len,b,low,high,a⟩ := ok
  obtain ⟨f,g⟩ := entrance h small e l len
  obtain ⟨u,w,left,right⟩ := receive (sound a f g) (by omega)
  exact ⟨t+u,w,by omega,by omega⟩

end Rule30.HiddenBeacon
