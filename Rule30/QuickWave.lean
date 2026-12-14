import Rule30.QuickSeven

/-!
A moving front is specified by a finite word and a finite set
of allowed continuations. The earlier cells follow the seven-tick
background. The rest of the row is unrestricted.
-/
namespace Rule30.Quick.Seven
open Rule30.Rotor.Front

structure Strip where
  size : Nat
  bits : Nat
  guard : Class
  deriving DecidableEq

structure Seen (s : Strip) (x : Row) (j : Int) (t : Nat) : Prop where
  aligned : j%15=0
  before : ∀ i<j, x i=base t i
  inside : Fits x j s.size s.bits
  after : Guard s.guard x (j+s.size)

def body (s : Strip) (t : Nat) :=
  Watched.tick (base t (-1)) s.bits % 2^(s.size-1)

abbrev Tick (t : Nat) (s u : Strip) (p : Plan) :=
  2≤s.size ∧ s.bits.testBit 0=base t 0 ∧
  p.input=s.bits >>> (s.size-2) ∧ Valid s.guard u.guard p ∧
  u.size=s.size-1+p.gain ∧ u.bits=(body s t ||| (p.fixed <<< (s.size-1)))

variable {s u : Strip} {x : Row} {j : Int} {t : Nat} {p : Plan}

private theorem Seen.body (h : Seen s x j t) :
    Fits (step x) j (s.size-1) (Seven.body s t) := by
  intro i hi
  rw [Seven.body,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  cases i with
  | zero =>
    rw [Watched.tick_zero,step,Int.natCast_zero,Int.add_zero,
      h.before _ (by omega),show base t (j-1)=base t (-1) by
        rw [show j-1=j+(-1) by omega,shift _ _ _ h.aligned]]
    have a := h.inside 0 (by omega)
    have b := h.inside 1 (by omega)
    rw [Int.natCast_zero,Int.add_zero] at a
    rw [Int.natCast_one] at b
    rw [a,b]
  | succ i =>
    rw [Watched.tick_next,step,show j+↑(i+1:Nat)-1=j+↑i by omega,
      show j+↑(i+1:Nat)+1=j+↑(i+2:Nat) by omega,
      h.inside i (by omega),h.inside (i+1) (by omega),h.inside (i+2) (by omega)]

theorem Seen.tick (h : Seen s x j t) (a : Tick t s u p) : Seen u (step x) j (t+1) := by
  obtain ⟨size,first,input,v,w,z⟩ := a
  have r : Fits x (j+↑s.size-2) 2 p.input := by
    intro i hi
    rw [input,Nat.testBit_shiftRight,
      show j+↑s.size-2+↑i=j+↑(s.size-2+i:Nat) by omega,h.inside _ (by omega)]
  obtain ⟨q,m⟩ := v.step h.after r
  refine ⟨h.aligned,?_,?_,?_⟩
  · intro i hi
    have e : x (i+1)=base t (i+1) := by
      by_cases lt : i+1<j
      · exact h.before _ lt
      have y := h.inside 0 (by omega)
      rw [first,←shift t j 0 h.aligned,Int.natCast_zero,Int.add_zero] at y
      rw [show i+1=j by omega]
      exact y
    rw [←evolve,step,step,h.before _ (by omega),h.before _ hi,e]
  · have y : Fits (step x) (j+↑(s.size-1:Nat)) p.gain p.fixed := by
      intro i hi
      have e := q i hi
      rw [Ruler.frame,show j+↑s.size-2+↑i+↑(1:Nat)=j+↑(s.size-1:Nat)+↑i by omega] at e
      exact e
    rw [w,z]
    exact h.body.join y (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  obtain ⟨i,hi,y⟩ := m
  refine ⟨i,hi,?_⟩
  intro k hk
  have e := y k hk
  rw [Ruler.frame,show j+↑s.size-2+↑p.gain+↑k+↑(1:Nat)=j+↑u.size+↑k by omega] at e
  exact e

abbrev Lit (s : Strip) (d : Nat) := s.bits.testBit d=false ∧ s.bits.testBit (d+1)=true

abbrev Basic (s : Strip) (t : Nat) :=
  1<s.size ∧ ¬Lit s 0 ∧ (t≤20 → 16<s.size ∧ (Lit s 15 ↔ t=20))

def Lamp (j : Int) (t : Nat) (x : Row) :=
  (0≤j → ¬Watched.alarm.fires x) ∧
    (j= -15 → t≤20 → (Watched.alarm.fires x ↔ t=20))

theorem Seen.lamp (h : Seen s x j t) (d : Nat) (a : d+1<s.size) (e : j+↑d=0) :
    Watched.alarm.fires x ↔ Lit s d := by
  have p := h.inside d (by omega)
  have q := h.inside (d+1) a
  rw [e] at p
  rw [show j+↑(d+1:Nat)=1 by omega] at q
  rw [Watched.alarm_iff,p,q]

theorem Seen.basic (h : Seen s x j t) (c : Basic s t) : Lamp j t x := by
  constructor
  · intro lo
    by_cases eq : j=0
    · exact fun p => c.2.1 ((h.lamp 0 c.1 (by omega)).mp p)
    intro p
    have := h.aligned
    rw [Watched.alarm_iff,h.before _ (by omega),h.before _ (by omega)] at p
    exact quiet t ((Watched.alarm_iff _).mpr p)
  intro e a
  exact (h.lamp 15 (c.2.2 a).1 (by omega)).trans (c.2.2 a).2

/-- The eight cells immediately to the right do not form either instruction payload. -/
def Clear (x : Row) := ∀ b : Bool, ¬ ∀ i : Fin 8,
  x (1+↑i.val)=(if b then (120:Nat) else 28).testBit i.val

theorem clear (t : Nat) : Clear (base t) := by
  have h : ∀ d : Fin 7, ∀ b : Bool, ¬ ∀ i : Fin 8,
      (tile d.val).testBit ((1+↑i.val:Int)%15).toNat=
        (if b then (120:Nat) else 28).testBit i.val := by decide +kernel
  exact h ⟨t%7,by omega⟩

abbrev Clean (s : Strip) (d : Nat) := ∀ b : Bool, ¬ ∀ i : Fin 8,
  s.bits.testBit (d+1+i.val)=(if b then (120:Nat) else 28).testBit i.val

abbrev Check (s : Strip) (t : Nat) :=
  Basic s t ∧ 23<s.size ∧ (∀ i : Fin 7, s.bits.testBit i.val=base t i.val) ∧
  Clean s 0 ∧ (t≤20 → Clean s 15)

def Read (j : Int) (t : Nat) (x : Row) :=
  Lamp j t x ∧ (0≤j → Clear x) ∧ (j= -15 → t≤20 → Clear x) ∧
    (30≤j → ∀ i : Int, i≤25 → x i=base t i)

theorem Seen.clean (h : Seen s x j t) (d : Nat) (a : d+8<s.size) (e : j+↑d=0)
    (c : Clean s d) : Clear x := by
  intro b m
  apply c b
  intro i
  have q := h.inside (d+1+i.val) (by omega)
  rw [show j+↑(d+1+i.val:Nat)=1+↑i.val by omega] at q
  exact q.symm.trans (m i)

theorem Seen.check (h : Seen s x j t) (c : Check s t) : Read j t x := by
  obtain ⟨a,b,l,d,e⟩ := c
  have u := h.aligned
  have g : 30≤j → ∀ i : Int, i≤25 → x i=base t i := by
    intro hi i q
    by_cases z : i<j
    · exact h.before _ z
    have p := h.inside (i-j).toNat (by omega)
    have w := l ⟨(i-j).toNat,by omega⟩
    have r : base t (↑(i-j).toNat)=base t i := by
      rw [←shift t j _ u,show j+↑(i-j).toNat=i by omega]
    rw [show j+↑(i-j).toNat=i by omega] at p
    exact p.trans (w.trans r)
  refine ⟨h.basic a,?_,fun f z => h.clean 15 (by omega) (by omega) (e z),g⟩
  intro lo
  by_cases f : j=0
  · exact h.clean 0 (by omega) (by omega) d
  intro v m
  apply clear t v
  intro i
  rw [←h.before _ (by omega)]
  exact m i

end Rule30.Quick.Seven
