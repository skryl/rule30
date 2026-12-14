import Rule30.CenterCycle
import Rule30.Stream

/-!
A stationary one-bit register at cell 1. A four-tick command inverts it,
without firing the detector. A 32-tick command reports the old value at
tick three and loads a new value. The detector checks just 1001 at sites
0 through 3 and is silent at every other tick.
-/

namespace Rule30.Stationary
open Center Center.Masks Center.Reverse Center.Cycle

def alarm : Detector := ⟨0,[true,false,false,true],by decide⟩

inductive Op where
  | flip
  | read (value : Bool)
  deriving DecidableEq, Repr

def Op.ticks : Op → Nat
  | .flip => 4
  | .read _ => 32

def Op.write : Op → Bool → Bool
  | .flip, b => !b
  | .read v, _ => v

def Op.ask : Op → Bool
  | .flip => false
  | .read _ => true

def Op.bit : Op → Nat → Bool
  | .flip, t => decide (t ≠ 3)
  | .read v, t => !(v && decide (t=31))

def Drives (x : Row) (o : Op) :=
  ∀ t < o.ticks, run x t 0 = o.bit t

/-- When site zero is low, a zero at site one keeps the control
independent of the data. -/
def Masked (x : Row) := x 0 = false → x 1 = false

private def code (b : Bool) := mask 13 false b
private def low := zeroes 13 0
private def high3 := full 13 ^^^ zeroes 13 2
private def tag := low &&& zeroes 13 1 &&& high3
private def away := full 13 ^^^ tag

private def wait (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => away &&& pre 13 true (wait a n)

private def zone (b : Bool) : Nat :=
  if b then 0x800000000800000080000000000000000000000080000000000080000000800000000000080000008000000000000000800000000000000008000000800000000000000008000000800000000000000000000000800000000000000000000000000000000000000000008000000000008000000000000000800000000800000080000000000000008000000000000000000000000000000000008000000080000000000008000000800000000000000000000000080000000000000080000000000000000800000080000000000000000000000000000000000080000000000000000000800000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000000000800000008000000000000800000080000000000000000000000008000000080000008000000000000000080000008000000000000000000000008000000000008000000000000000000000000000800000000000000080000000000080008000000000000000000000000800000080000000000000000000000080000000000080000000000000000000080000008000000000000000800000000000000008000000800080000000000008000000800000000000000000000000000000008000000000000000000000000000000080000000000000008000000080000000000080000000000080000000000000008000000000000000000000000000000000008000000080000000000008000000800000000000000000000000000000000800000080000000000000000800000080000000000000000000000080000000000000000000000000000000000000000000000000000000800000000000000080000000000000008000000000000000800000000000000000000000000000000000800000008000000000000800000080000000000000000000000008000000000000008000000000000000080000008000000000000000000000000000000000008000000000000000000080000000800000000000000080000000000000008000000000000000800000000000000080000000000000000000000000000000000080000000800000000000080000008000000000000000000000000800000000000000800000000000000008000000800000000000000000000000800000000000800000000000000000000000000080000000000000008000000000000000800000000000000000000000080000008000000000000000000000008000000000000000000000000000000008000000800000000000000000000000000000000000000080008000000000000800000080000000000000000000000080000000000000000000000000000000000000008000000000000000800000000000000000008000000
  else 0x4000400000000404000040004000000000000010000004000000040040000000400040000000040400004000000000000000400000000400000040100000400000000000400004040000400000000000000000100000040000004000404000000400000000000000000040104040004400004000000040000000440040000404000044000000040440004000400000000400400000000000000004004000000040004000000044040000400000000040000040100000044000000010000440000000000000000404000040000000004004000000000004000000001040000000000000100000040000004000400040400000400000000000400040000000004000004000000004040000400000000000040040000000000000000400400000004000000040000404000040000000004000004010000004000000400000004000000000044000040400004000000000400000001000000400000040004040000004000000000004000000400000000044000040000000400000004000000044000000400040000400000044000000004000000010000004000000400040400000000000000000040400004000000000400000400000000400000040000004400040004000000044040000400000000040040000000000000000004000404000000400400000000004000040000000000440004000000004000000400040004000000040000000040400004000000000000000000000000000000004004000000040000000000004040000400000000000000040000000040000004000000040000000000040000404000040000000000000000010000004000000400040400000040000000000000000004000000000440000400000004000000040000000040400004400000004044000400040000000040040000000000000000400400000004000400000004404000040000000004000004010000004400000001000044000000000000000040400004000000000400400000000000400000000104000000000000010000004000000400040004040000040000000000040004000000000440000440000000404400040004000000004004000000000000000040040000000400040000000440400004000000000400000401000000440000000100004400000000000400004000000400000000040000000100000040000004000404000000400000000000400000040000000004400004000000040000000400000004000000000004000040400004000000000000000001000000400000040004040000040000000000004040000400000000040000040000000000000000010000440004000000000000404000040000000000000000010000004000000400040400000000000000000000400004000000000440000400000000000000040004000000

private def reload :=
  wait (zone false) 28 &&& wait (low &&& pre 13 false (zone true)) 27

private def test (b : Bool) := if b then tag else away
private def final (b : Bool) :=
  (low &&& test b) &&& (pre 13 false (zone (!b)) &&& pre 13 true reload)

private def entry (b : Bool) := code b &&& wait (final b) 3

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ b : Bool, zone b &&& entry b = zone b ∧
    (zone b).testBit (2730+b.toNat) = true := by decide +kernel

def Ready (x : Row) (b : Bool) := Member x 0 13 (zone b)

variable {x : Row} {a d n : Nat} {b : Bool}

private def At (x : Row) (a : Nat) := Member x 0 13 a

private theorem both : At x (a &&& d) ↔ At x a ∧ At x d := by
  simp only [At,Member,Nat.testBit_and,Bool.and_eq_true]

private theorem advance (v : At x (pre 13 b a)) (h : x 0 = b) : At (step x) a := by
  rw [← h] at v
  exact pre_step _ _ _ _ v

private theorem low_ok (h : At x low) : x 1 = false := by
  rw [At,Member,low,zeroes_bit (by decide) (short _ _ _),word_bit _ _ (by decide)] at h
  simpa using h

theorem alarm_iff (x : Row) :
    alarm.fires x ↔ x 0=true ∧ x 1=false ∧ x 2=false ∧ x 3=true := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩⟩
  · rintro ⟨h,j,k,l⟩ ⟨v,hv⟩
    change v<4 at hv
    match v with
    | 0 => exact h
    | 1 => exact j
    | 2 => exact k
    | 3 => exact l
    | _+4 => omega

private theorem tag_ok : At x tag ↔ x 1=false ∧ x 2=false ∧ x 3=true := by
  rw [tag,both,both,low,high3]
  simp only [At,Member,Nat.testBit_xor,full_bit, decide_eq_true (short _ _ _),
    zeroes_bit (show 0<13 by decide) (short _ _ _),
    zeroes_bit (show 1<13 by decide) (short _ _ _),
    zeroes_bit (show 2<13 by decide) (short _ _ _),
    word_bit _ _ (show 0<13 by decide),word_bit _ _ (show 1<13 by decide),
    word_bit _ _ (show 2<13 by decide)]
  change (((!x 1) = true ∧ (!x 2) = true) ∧ (true ^^ !x 3) = true) ↔ _
  simp [and_assoc]

private theorem away_ok : At x away ↔ ¬At x tag := by
  rw [away,At,Member,Nat.testBit_xor,full_bit,decide_eq_true (short _ _ _),At,Member]
  simp

private theorem test_ok (h : At x (test b)) :
    alarm.fires x ↔ x 0=true ∧ b=true := by
  rw [alarm_iff,←tag_ok]
  cases b with
  | false =>
    change At x away at h
    simp [away_ok.mp h]
  | true =>
    change At x tag at h
    simp [h]

private theorem wait_ok (v : At x (wait a n)) (h : ∀ t < n, run x t 0 = true) :
    At (run x n) a ∧ ∀ t < n, ¬alarm.fires (run x t) := by
  induction n generalizing x with
  | zero => exact ⟨v,by intros;omega⟩
  | succ n ih =>
    rw [wait,both] at v
    have next (t : Nat) : run (step x) t = run x (t+1) := by
      rw [Nat.add_comm,run_add];rfl
    have nstep := ih (advance v.2 (h 0 (by omega))) (by
      intro t ht
      rw [next,h _ (by omega)])
    refine ⟨by rw [← next];exact nstep.1,?_⟩
    rintro (_|t) ht
    · rw [alarm_iff,← tag_ok]
      exact fun hh => away_ok.mp v.1 hh.2
    · rw [← next]
      exact nstep.2 t (by omega)

private theorem Ready.checked (h : Ready x b) : At x (entry b) := by
  have v : At x (zone b &&& entry b) := by rw [(table b).1];exact h
  exact (both.mp v).2

theorem Ready.value (h : Ready x b) : x 1 = b := by
  have v := (both.mp h.checked).1
  cases b with
  | false => exact low_ok v
  | true =>
    rw [At,Member,code,mask] at v
    simp only [Bool.false_eq_true,if_false,if_true,Nat.testBit_xor,full_bit,
      decide_eq_true (short _ _ _),zeroes_bit (show 0<13 by decide) (short _ _ _),
      word_bit _ _ (show 0<13 by decide)] at v
    simpa using v

private theorem reload_ok (v : At x reload)
    (h : ∀ t < 28, run x t 0 = !(b && decide (t=27))) :
    Ready (run x 28) b ∧ ∀ t < 28, Masked (run x t) ∧ ¬ alarm.fires (run x t) := by
  rw [reload,both] at v
  cases b with
  | false =>
    have r := wait_ok v.1 (by intro t ht;simpa using h t ht)
    refine ⟨r.1,?_⟩
    intro t ht
    exact ⟨by unfold Masked;rw [h t ht];simp,r.2 t ht⟩
  | true =>
    have r := wait_ok v.2 (by
      intro t ht
      rw [h t (by omega),decide_eq_false (by omega)]
      rfl)
    have lo : run x 27 0 = false := h 27 (by omega)
    obtain ⟨e,f⟩ := both.mp r.1
    refine ⟨advance f lo,?_⟩
    intro t ht
    by_cases last : t=27
    · subst t
      exact ⟨fun _ => low_ok e,by rw [alarm_iff,lo];simp⟩
    exact ⟨by unfold Masked;rw [h t ht,decide_eq_false last];simp,r.2 t (by omega)⟩

/-- A physical clock boundary, with exact detector behavior at every
intermediate tick. Any cells after the 13-cell window may be arbitrary. -/
theorem Ready.execute {o : Op} (v : Ready x b) (h : Drives x o) :
    Ready (run x o.ticks) (o.write b) ∧
    ∀ t < o.ticks, Masked (run x t) ∧
      (alarm.fires (run x t) ↔ t=3 ∧ o.ask=true ∧ b=true) := by
  have prelude (t : Nat) (ht : t<3) : run x t 0 = true := by
    cases o <;> rw [h _ (by simp only [Op.ticks];omega),Op.bit] <;>
      simp [show t≠3 by omega,show t≠31 by omega]
  have s := wait_ok (both.mp v.checked).2 prelude
  rw [final,both,both,both] at s
  obtain ⟨⟨⟨low3,test3⟩,off,on⟩,silent⟩ := s
  have early (t : Nat) (ht : t < 3) :
      Masked (run x t) ∧ (alarm.fires (run x t) ↔ t=3 ∧ o.ask=true ∧ b=true) := by
    exact ⟨by unfold Masked;rw [prelude t ht];simp,
      by simp [silent t ht,show t≠3 by omega]⟩
  cases o with
  | flip =>
    have last : run x 3 0 = false := h 3 (by decide)
    refine ⟨advance off last,?_⟩
    intro t ht
    change t<4 at ht
    by_cases eq : t=3
    · subst t
      exact ⟨fun _ => low_ok low3,by rw [test_ok test3,last];simp [Op.ask]⟩
    exact early t (by omega)
  | read c =>
    have last : run x 3 0 = true := by simpa [Op.bit] using h 3 (by simp [Op.ticks])
    have more := reload_ok (x:=run x 4) (b:=c) (advance on last) (by
      intro t ht
      rw [← run_add,h _ (by change 4+t<32;omega),Op.bit,
        decide_eq_decide.mpr (show 4+t=31 ↔ t=27 by omega)])
    refine ⟨by rw [←run_add] at more;exact more.1,?_⟩
    intro t ht
    change t<32 at ht
    by_cases small : t<3
    · exact early t small
    by_cases eq : t=3
    · subst t
      exact ⟨fun _ => low_ok low3,by rw [test_ok test3,last];simp [Op.ask]⟩
    have endTick := more.2 (t-4) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega : 4≤t)] at endTick
    exact ⟨endTick.1,by simp [endTick.2,eq]⟩

/-- All storage cells except site one are initial constants. -/
def seed (b : Bool) : Row := fun i =>
  if i=1 then b else decide (1<i ∧ i≤13 ∧ i%2=0)

theorem initial (b : Bool) : Ready (seed b) b := by
  have eq : word (seed b) (0+1) 13 = 2730+b.toNat := by
    cases b <;> decide +kernel
  rw [Ready,Member,eq]
  exact (table b).2

theorem Ready.change {y : Row} (v : Ready x b)
    (eq : ∀ i : Int, 1 ≤ i → i ≤ 13 → y i = x i) : Ready y b := by
  have same : word y (0+1) 13 = word x (0+1) 13 := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k<13
    · rw [word_bit _ _ hk,word_bit _ _ hk,eq _ (by omega) (by omega)]
    have off (z : Row) : (word z (0+1) 13).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [off,off]
  rw [Ready,Member,same]
  exact v

theorem start (fill : ∀ i : Int, 2 ≤ i → i ≤ 13 → x i = decide (i%2=0)) :
    Ready x (x 1) := by
  apply (initial _).change
  intro i lo hi
  by_cases eq : i=1
  · simp [eq,seed]
  rw [seed,if_neg eq,fill _ (by omega) hi]
  simp [hi,show 1<i by omega]

end Rule30.Stationary
