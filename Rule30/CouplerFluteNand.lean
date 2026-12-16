import Rule30.CouplerFluteRoute

/-! Two independently mounted literals provide the same first word
in all four cases. Two later rounds emit a NAND result and its
complement, followed by the permanent value one. -/
namespace Rule30.Coupler.Flute
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v : Nat}

variable {r s : Bool}

def code (b : Bool) : Nat → Nat
  | 0 => if b then 0 else 4
  | 1 => if b then 1 else 0
  | _ => 1

def Answer (x : Row) (a : Int) (b : Bool) := ∀k,source x a k=code b k

theorem inputCount (x : Row) (a : Int) (l : 6≤n) :
    level ((word x a n%64)/2)=count x a := by
  rw [show (64:Nat)=2^6 by rfl,shorter _ _ l,tail]
  rfl

theorem shift (x : Row) (a : Int) (k : Nat) :
    source x a (k+1)=source (run x 16) a k := by
  rw [source,source,show 16*(k+1)=16+16*k by omega,run_add]

theorem quick (h : Ready x a) (e : immediate (word x a 16)=true) :
    Answer x a true := by
  rw [immediate,Bool.and_eq_true,decide_eq_true_eq,inputCount _ _ (by decide),
    show (8192:Nat)=2^13 by rfl,shorter _ _ (by decide)] at e
  intro k
  cases k with
  | zero => exact e.1
  | succ k =>
    rw [shift,sustained (restore h) (landed h e.2)]
    cases k <;> rfl

theorem delay (h : Ready x a) (e : later (word x a 16)=true) :
    Answer x a false := by
  rw [later,Bool.and_eq_true,decide_eq_true_eq,inputCount _ _ (by decide)] at e
  have p := quick (restore h)
    (cover (d:=16) (t:=0) (k:=16) h immediate e.2)
  intro k
  cases k with
  | zero => exact e.1
  | succ k =>
    rw [shift,p]
    cases k with
    | zero => rfl
    | succ k => cases k <;> rfl

theorem decode (h : Ready x a) (e : pick r (word x a 16)=true) : Answer x a r := by
  cases r
  · exact delay h e
  exact quick h e

theorem received (h : Mount x a r s) : checked r s (word (run x 16) a 16)=true := by
  have q := routed r s
  rw [←h.2] at q
  have e := cover (d:=19) (t:=0) (k:=16) h.1 (inbox r s) q
  simp only [inbox,decide_eq_true_eq,Nat.zero_add,show (65536:Nat)=2^16 by rfl,
    shorter _ _ (by decide : 16≤19)] at e
  rcases e with d|d|d
  · rw [d];exact (arrivals r s).1
  · rw [d];exact (arrivals r s).2.1
  rw [d];exact (arrivals r s).2.2

theorem compute (h : Mount x a r s) : Answer (run x 16) a (!(r && s)) := by
  have q := received h
  rw [checked,Bool.and_eq_true] at q
  exact decode (restore h.1) q.1

theorem common (h : Mount x a r s) : source x a 0=4 := by
  change count x a=4
  rw [←inputCount x a (by decide : 6≤19),h.2]
  cases r <;> cases s <;> decide +kernel

theorem signal (e : Answer x a r) (k : Nat) :
    Call x a k ↔ k=if r then 0 else 1 := by
  rw [←select,e]
  cases k with
  | zero => cases r <;> decide
  | succ k =>
    cases k with
    | zero => cases r <;> decide
    | succ k => cases r <;> simp [code]

theorem nand (h : Mount x a r s) (k : Nat) :
    Call x a k ↔ k=if r && s then 2 else 1 := by
  cases k with
  | zero =>
    rw [←select,common h]
    split <;> decide
  | succ k =>
    rw [←select,shift,select,signal (compute h)]
    cases r <;> cases s <;> simp

theorem report (h : Mount x a r s) :
    Report x a t ↔ t=if r && s then 44 else 28 := by
  rw [exactTime h.1]
  constructor
  · rintro ⟨k,d,p⟩
    rw [nand h] at d
    split <;> rename_i u
    · rw [if_pos u] at d;omega
    rw [if_neg u] at d;omega
  intro e
  refine ⟨_,(nand h _).mpr rfl,?_⟩
  split <;> rename_i d
  · rw [if_pos d] at e;omega
  rw [if_neg d] at e;omega

end Rule30.Coupler.Flute
