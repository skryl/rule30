import Rule30.DoubleRelayBobbinTrackHeddleLoop

/-! At site 2 alone, a suffix of 110 or 10001000 announces the
next registered value. This recognizes every update and excludes
every other date. The initial operand at tick zero is not announced. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle
open Center.Reverse (word short)
set_option Elab.async false

def sample (x : Row) (t : Nat) := run x t 2

def mark (a b c d e f g h : Bool) : Prop :=
  (f=true ∧ g=true ∧ h=false) ∨
  (a=true ∧ b=false ∧ c=false ∧ d=false ∧ e=true ∧ f=false ∧ g=false ∧ h=false)

instance (a b c d e f g h : Bool) : Decidable (mark a b c d e f g h) := by
  unfold mark;infer_instance

def heard (x : Row) (t : Nat) :=
  mark (sample x t) (sample x (t+1)) (sample x (t+2)) (sample x (t+3))
    (sample x (t+4)) (sample x (t+5)) (sample x (t+6)) (sample x (t+7))

private def triples (i : Nat) :=
  [0x27,0x72,0x95,0xd2,0x95,0xd2,0x94,0xc2,0x09,0x33,0x15][i%11]!

private def ok (i : Nat) (a b c : Bool) :=
  (triples i).testBit (a.toNat+2*b.toNat+4*c.toNat)=true

private instance (i : Nat) (a b c : Bool) : Decidable (ok i a b c) := by
  unfold ok;infer_instance

private def middle (a b c d e : Bool) :=
  localRule (localRule a b c) (localRule b c d) (localRule c d e)

private theorem checked : ∀j : Fin 11,∀z : Fin 64,
    (mask j.val).testBit z.val=true →
    let u := z.val.testBit
    ok j.val (u 2) (localRule (u 1) (u 2) (u 3)) (middle (u 0) (u 1) (u 2) (u 3) (u 4)) := by
  decide +kernel

variable {x : Row}

private theorem trace (h : Ready x) (t : Nat) :
    ok t (sample x t) (sample x (t+1)) (sample x (t+2)) := by
  have v := checked ⟨t%11,by omega⟩ ⟨word (run x t) 0 6,short ..⟩ (h.always t).tape
  dsimp only at v
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide),
    Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide),
    Center.word_bit _ _ (by decide)] at v
  unfold ok triples at v
  rw [Nat.mod_mod] at v
  exact v

private theorem unique (j : Fin 11) (a b c d e f g h : Bool)
    (p : ok j.val a b c) (q : ok (j.val+1) b c d) (r : ok (j.val+2) c d e)
    (s : ok (j.val+3) d e f) (t : ok (j.val+4) e f g) (u : ok (j.val+5) f g h) :
    mark a b c d e f g h ↔ j.val=3 := by
  constructor
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
    · exact (show ∀k : Fin 11,ok (k.val+5) true true false → k.val=3 by decide +kernel) j u
    revert j
    decide +kernel
  intro z
  rw [z] at p q r s t u
  have x : (f=true ∧ g=true ∧ h=false) ∨ (f=false ∧ g=false ∧ h=false) :=
    (show ∀i j k : Bool,ok 8 i j k →
      (i=true ∧ j=true ∧ k=false) ∨ (i=false ∧ j=false ∧ k=false) by decide) f g h u
  rcases x with x|⟨rfl,rfl,rfl⟩
  · exact Or.inl x
  have y := (show ∀i : Bool,ok 7 i false false → i=true by decide) e t
  subst e
  have y := (show ∀i : Bool,ok 6 i true false → i=false by decide) d s
  subst d
  have y := (show ∀i : Bool,ok 5 i false true → i=false by decide) c r
  subst c
  have y := (show ∀i : Bool,ok 4 i false false → i=false by decide) b q
  subst b
  have y := (show ∀i : Bool,ok 3 i false false → i=true by decide) a p
  subst a
  exact Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


private theorem periodic (t j : Nat) (a b c : Bool) :
    ok (t%11+j) a b c ↔ ok (t+j) a b c := by
  unfold ok triples
  rw [Nat.mod_add_mod]

namespace Read

/-- The observer requires only these overlapping three-bit restrictions. -/
def Legal (v : Nat → Bool) := ∀t,ok t (v t) (v (t+1)) (v (t+2))

def signal (v : Nat → Bool) (t : Nat) :=
  mark (v t) (v (t+1)) (v (t+2)) (v (t+3)) (v (t+4)) (v (t+5)) (v (t+6)) (v (t+7))

variable {v w : Nat → Bool}

theorem initial (h : Ready x) : Legal (sample x) := trace h

theorem Legal.marker (h : Legal v) (t : Nat) : signal v t ↔ t%11=3 := by
  apply unique ⟨t%11,by omega⟩
  · exact (periodic t 0 _ _ _).mpr (h t)
  · exact (periodic t 1 _ _ _).mpr (h (t+1))
  · exact (periodic t 2 _ _ _).mpr (h (t+2))
  · exact (periodic t 3 _ _ _).mpr (h (t+3))
  · exact (periodic t 4 _ _ _).mpr (h (t+4))
  · exact (periodic t 5 _ _ _).mpr (h (t+5))

/-- No short marker can arrive during the observer's initial fill. -/
theorem Legal.short (h : Legal v) {t : Nat} (a : v t=true)
    (b : v (t+1)=true) (c : v (t+2)=false) : t%11=8 := by
  have g := (periodic t 0 _ _ _).mpr (h t)
  rw [a,b,c] at g
  exact (show ∀j : Fin 11,ok j.val true true false → j.val=8 by decide)
    ⟨t%11,by omega⟩ g

/-- At any whole turn a new legal trace can start with either
register value. Neither crossing triple can create a false marker. -/
theorem Legal.join (a : Legal v) (b : Legal w) (n : Nat) :
    Legal (fun t => if t<11*n then v t else w (t-11*n)) := by
  intro t
  by_cases f : t+2<11*n
  · simpa only [if_pos f,if_pos (show t<11*n by omega),
      if_pos (show t+1<11*n by omega)] using a t
  by_cases g : 11*n≤t
  · simp only [if_neg (by omega : ¬t<11*n),if_neg (by omega : ¬t+1<11*n),
      if_neg (by omega : ¬t+2<11*n)]
    have z := b (t-11*n)
    rw [show t-11*n+1=t+1-11*n by omega,show t-11*n+2=t+2-11*n by omega] at z
    unfold ok triples at z ⊢
    rwa [show (t-11*n)%11=t%11 by omega] at z
  have z := a t
  have p := b 0
  rcases (show t+2=11*n ∨ t+1=11*n by omega) with l|l
  · have e := (periodic t 0 _ _ _).mpr z
    rw [show t%11=9 by omega] at e
    simp only [if_pos (show t<11*n by omega),if_pos (by omega : t+1<11*n),if_neg f,
      show t+2-11*n=0 by omega]
    apply (periodic t 0 _ _ _).mp
    rw [show t%11=9 by omega]
    exact (show ∀u q r s : Bool,ok 9 u q r → ok 9 u q s by decide) _ _ _ _ e
  have e := (periodic t 0 _ _ _).mpr z
  rw [show t%11=10 by omega] at e
  simp only [if_pos (show t<11*n by omega),if_neg (by omega : ¬t+1<11*n),if_neg f,
    show t+1-11*n=0 by omega,show t+2-11*n=1 by omega]
  apply (periodic t 0 _ _ _).mp
  rw [show t%11=10 by omega]
  exact (show ∀u q r s y z : Bool,ok 10 u q r → ok 0 s y z → ok 10 u s y by decide)
    _ _ _ _ _ _ e p

end Read

theorem Ready.heard (h : Ready x) (t : Nat) : heard x t ↔ t%11=3 :=
  (Read.initial h).marker t

theorem Ready.announce (h : Ready x) (t : Nat) (v : Bool) :
    Heddle.heard x t ∧ sample x (t+8)=v ↔
    ∃n,t=11*n+3 ∧ update (sample x (11*n)) (fresh x n)=v := by
  rw [h.heard]
  constructor
  · rintro ⟨p,q⟩
    refine ⟨t/11,by omega,?_⟩
    rw [sample,←h.loop]
    rw [sample,show t+8=11*(t/11+1) by omega] at q
    exact q
  rintro ⟨n,rfl,q⟩
  rw [sample,show 11*n+3+8=11*(n+1) by omega,h.loop]
  exact ⟨by omega,q⟩

end Rule30.DoubleRelay.Bobbin.Track.Heddle
