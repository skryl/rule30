import Rule30.CompassQueueEchoGap

/-!
Keep the launch row as a reference. Four times in succession, take
the first strictly later strobe whose first 1 lies farther to the
left. Only the row heads move. The four times in the proof are
consequences of these comparisons.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Echo
open CTS (Program)
open Pulse (Word)

def Later (L : Trace) (s u v : Nat) : Prop :=
  u<v ∧ compareAt L s v true ∧ ∀ k, u<k → k<v → compareAt L s k false

structure Stamps where
  one : Nat
  two : Nat
  three : Nat
  four : Nat

structure Contacts (L : Trace) (s : Nat) (z : Stamps) : Prop where
  one : Later L s s z.one
  two : Later L s z.one z.two
  three : Later L s z.two z.three
  four : Later L s z.three z.four

variable {L : Trace} {s t u v j : Nat} {z z' : Stamps}

theorem Later.unique (h : Later L s u v) (g : Later L s u t) : v=t := by
  by_cases a : v<t
  · have := Scan.unique h.2.1 (g.2.2 _ h.1 a)
    contradiction
  by_cases b : t<v
  · have := Scan.unique g.2.1 (h.2.2 _ g.1 b)
    contradiction
  omega

theorem Contacts.unique (h : Contacts L s z) (g : Contacts L s z') : z=z' := by
  have a := h.one.unique g.one
  have b := h.two.unique (a.symm ▸ g.two)
  have c := h.three.unique (b.symm ▸ g.three)
  have d := h.four.unique (c.symm ▸ g.four)
  cases z;cases z'
  simp_all

def expected (s j : Nat) : Stamps :=
  ⟨s+1*2^j,s+3*2^j,s+5*2^j,s+7*2^j⟩

variable {p : Program} {w : Word}

private theorem next (h : Launch p L s j w) (a : s≤u) (b : u<v)
    (short : v≤u+2^(j+1)) (hit : 2^(j+1) ∣ launch j w+(v-s)) :
    Later L s u v := by
  refine ⟨b,?_,?_⟩
  · simpa only [Nat.add_sub_of_le (show s≤v by omega),decide_eq_true hit] using h.scan (v-s)
  intro k lo hi
  have ne : ¬ 2^(j+1) ∣ launch j w+(k-s) := by
    intro d
    have a' : 2^(j+1) ∣ v-k := by
      rw [show v-k=(launch j w+(v-s))-(launch j w+(k-s)) by omega]
      exact Nat.dvd_sub hit d
    have := Nat.le_of_dvd (by omega : 0<v-k) a'
    omega
  simpa only [Nat.add_sub_of_le (show s≤k by omega),decide_eq_false ne] using h.scan (k-s)

theorem Launch.contacts (h : Launch p L s j w) : Contacts L s (expected s j) := by
  have pos := Nat.two_pow_pos j
  have e : 2^(j+1)=2^j*2 := Nat.pow_succ _ _
  have a : 2^(j+1) ∣ launch j w+1*2^j := by
    rw [formula,Nat.one_mul,←Nat.mul_succ,e,←twice w]
    exact Nat.mul_dvd_mul_left _ (by omega)
  have more (m : Nat) (g : 2^(j+1) ∣ launch j w+m*2^j) :
      2^(j+1) ∣ launch j w+(m+2)*2^j := by
    rw [Nat.add_mul,←Nat.add_assoc,Nat.mul_comm 2 (2^j),←e]
    exact Nat.dvd_add g (Nat.dvd_refl _)
  have b := more 1 a
  have c := more 3 b
  have d := more 5 c
  constructor <;> simp only [expected] <;>
    apply next h (by omega) (by omega) (by omega) <;>
    rw [Nat.add_sub_cancel_left] <;> assumption

theorem Launch.level (h : Launch p L s j w) {m d k : Nat}
    (eq : body w+1+m=2^d*(2*k+1)) :
    (panel p).touch (L (s+m*2^j)) (j+d) := by
  rw [h,formula,Nat.mul_comm m,←Nat.mul_add,eq,←Nat.mul_assoc,←Nat.pow_add]
  exact (panel p).tagged ..

end Rule30.Rotor.Front.Pair.Compass.Queue.Echo
