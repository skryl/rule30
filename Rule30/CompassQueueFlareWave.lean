import Rule30.CompassQueueFlareBase

/-! A self-propagating return through the pure periodic background.
After 26 ticks its boundary is 13 sites to the left, with no
restrictions beyond the five-cell prefix. The fixed alarm is 0011. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)

def lit (x : Row) :=
  x (-2)=false ∧ x (-1)=false ∧ x 0=true ∧ x 1=true

def rings (x : Row) := ∃ t,lit (run x t)
def first (x : Row) (t : Nat) := lit (run x t) ∧ ∀ s<t,¬lit (run x s)

variable {x : Row} {a p : Int} {u t : Nat}

theorem first.rings (e : first x t) : rings x := ⟨t,e.1⟩

theorem first.unique (e : first x t) (h : first x u) : t=u := by
  rcases Nat.lt_trichotomy t u with b|b|b
  · exact False.elim (h.2 t b e.1)
  · exact b
  exact False.elim (e.2 u b h.1)

theorem first.shift (e : first (run x u) t) (h : ∀ j<u,¬lit (run x j)) :
    first x (u+t) := by
  constructor
  · rw [run_add];exact e.1
  intro i hi
  by_cases b : i<u
  · exact h i b
  rw [show i=u+(i-u) by omega,run_add]
  exact e.2 _ (by omega)

private theorem check : ∀ j : Fin 11,
    let z : Int := 12+13*↑j.val
    ¬(bit (z-2)=false ∧ bit (z-1)=false ∧ bit z=true ∧ bit (z+1)=true) := by
  decide +kernel

theorem Base.quiet (s : Base x a p) (g : 2≤a) (e : (p-a)%13=12) :
    ¬lit x := by
  let j : Fin 11 := ⟨((p-a)%143).toNat/13,by omega⟩
  have z : (p-a)%143=12+13*(j.val:Int) := by dsimp [j];omega
  let v := 12+13*(j.val:Int)
  intro f
  apply check j
  rw [←same (i:=p+(-2-a)) (j:=v-2) (by unfold v;omega),
    ←same (i:=p+(-1-a)) (j:=v-1) (by unfold v;omega),
    ←same (i:=p+(0-a)) (j:=v) (by unfold v;omega),
    ←same (i:=p+(1-a)) (j:=v+1) (by unfold v;omega),
    ←s _ (by omega),←s _ (by omega),←s _ (by omega),←s _ (by omega)]
  exact f

theorem Base.near (s : Base x 1 p) (e : p%143=91 ∨ p%143=130) :
    ¬lit x := by
  intro h
  have a := h.1
  rw [s _ (by decide)] at a
  rcases e with e|e
  · rw [same (j:=88) (by omega)] at a
    revert a;decide
  rw [same (j:=127) (by omega)] at a
  revert a;decide

/-- Each set is a bit mask indexed by a five-bit word, low site first. -/
def flight : Nat → Nat
  | 0 => 0x54555455
  | 1 => 0xefefefef
  | 2 => 0xcec6cec6
  | 3 => 0x45454545
  | 4 => 0x47474747
  | 5 => 0x666e666e
  | 6 => 0x11101110
  | 7 => 0xa8a8a8a8
  | 8 => 0x56d75656
  | 9 => 0xcec7cec4
  | 10 => 0xe6efe66e
  | 11 => 0x56575655
  | 12 => 0xd6d7d657
  | 13 => 0xcec7cec7
  | 14 => 0x202a202a
  | 15 => 0x282828a8
  | 16 => 0x1010100
  | 17 => 0x11101110
  | 18 => 0x88808880
  | 19 => 0x46464646
  | 20 => 0x10101010
  | 21 => 0x44404440
  | 22 => 0x8800880
  | 23 => 0x1010100
  | 24 => 0x2020200
  | 25 => 0x88808880
  | _ => 0

def phase (t : Nat) : Int := 47+39*↑t-↑(t/2)
def center (a : Int) (t : Nat) := a-↑(t/2)
def Wave (x : Row) (a : Int) (t : Nat) :=
  Band x (center a t) (phase t) 5 (flight (t%26))

set_option maxHeartbeats 2000000 in
private theorem route : ∀ i : Fin 26,
    let t := i.val
    Valid (phase t) (decide (t%2=1)) 5 (flight t) (flight ((t+1)%26)) := by
  decide +kernel

theorem modulo (t : Nat) : phase t%143=phase (t%26)%143 := by
  rw [show phase t=phase (t%26)+143*(7*(↑(t/26):Int)) by unfold phase;omega,
    Int.add_mul_emod_self_left]

theorem Wave.next (h : Wave x a t) : Wave (Rule30.step x) a (t+1) := by
  have u := route ⟨t%26,by omega⟩
  dsimp only at u
  have e : Band x (center a t) (phase (t%26)) 5 (flight (t%26)) :=
    Band.phase h (modulo t)
  have v := e.next u
  have b : center a t-back (decide (t%26%2=1))=center a (t+1) := by
    unfold center back
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  rw [b,show (t%26+1)%26=(t+1)%26 by omega] at v
  apply v.phase
  unfold phase back
  split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem Wave.run (h : Wave x a u) (t : Nat) :
    Wave (Rule30.run x t) a (u+t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.next

def site (n : Nat) : Int := 9+13*↑n
def flightTime (n : Nat) := 18+26*n

theorem Wave.dark {n : Nat} (h : Wave x (site n) t) (b : t<flightTime n) :
    ¬lit x := by
  have z := h.1
  unfold phase center site at z
  unfold flightTime at b
  by_cases k : 2≤9+13*(n:Int)-↑(t/2)
  · exact z.quiet k (by omega)
  rw [show 9+13*(n:Int)-↑(t/2)=1 by omega] at z
  apply z.near
  change phase t%143=91 ∨ phase t%143=130
  rw [modulo]
  rcases show t%26=16 ∨ t%26=17 by omega with f|f <;> rw [f] <;> decide

theorem Wave.arrives {n : Nat} (h : Wave x (site n) (flightTime n)) : lit x := by
  have g : Band x 0 25 5 (flight 18) := by
    unfold Wave at h
    rw [show center (site n) (flightTime n)=0 by unfold center site flightTime;omega,
      show flightTime n%26=18 by unfold flightTime;omega] at h
    exact h.phase (by unfold phase flightTime;omega)
  have table : ∀ i : Fin 32,(flight 18).testBit i.val=true →
      i.val.testBit 0=true ∧ i.val.testBit 1=true := by decide +kernel
  have k := table ⟨word x 0 5,short ..⟩ g.2
  simp only [word_bit _ _ (show 0<5 by decide),word_bit _ _ (show 1<5 by decide),
    Int.natCast_zero,Int.natCast_one,Int.add_zero,Int.zero_add] at k
  refine ⟨?_,?_,k⟩
  · rw [g.1 _ (by decide)];decide
  rw [g.1 _ (by decide)];decide

theorem Wave.signal {n : Nat} (h : Wave x (site n) u) (b : u≤flightTime n) :
    first x (flightTime n-u) := by
  have p := h.run (flightTime n-u)
  rw [Nat.add_sub_of_le b] at p
  exact ⟨p.arrives,fun j hj => (h.run j).dark (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare
