import Rule30.QuickStopFreeTwentyTable

/-! Encode an actual hypothetical periodic column using
two blocks of three phases and one block of five. For the
first six phases we retain the eastern bit in two cycles. -/
namespace Rule30.Quick.Stop.Free.Port.Lag20

def Cycles (x : Row) := ∀ t<37,run x t 20=run x (t+11) 20

def bead (a b c : Bool) :=
  if a then 1 else 2*b.toNat+4*c.toNat

def item (x : Row) (d : Bool) (t : Nat) :=
  bead (run x t 20) (run x t 21) (d && run x (t+11) 21)

def link (a b : Nat) := a=1 ∨ b=1 ∨ (a &&& b)=a

variable {x : Row} {t : Nat}

private theorem keep (a : run x t 20=false) (b : run x t 21=true) :
    run x (t+1) 21=true := by
  rw [run,step,localRule,show (21:Int)-1=20 by decide,a,b];simp

theorem joined (h : Cycles x) (l : t<11) (d : Bool) :
    link (item x d t) (item x d (t+1)) := by
  have u : ∀ a b c y z : Bool,(a=false → b=true → y=true) →
      (a=false → c=true → z=true) →
      ∀ e : Bool, link (bead a b c) (bead e y z) := by
    unfold link
    decide +kernel
  apply u
  · exact keep
  intro a b
  rw [Bool.and_eq_true] at b ⊢
  rw [show t+1+11=t+11+1 by omega]
  exact ⟨b.1,keep ((h t (by omega)).symm.trans a) b.2⟩

theorem valid (x : Row) (d : Bool) (t : Nat) :
    item x d t<8 ∧ (item x d t=1 ∨ item x d t%2=0) := by
  have h : ∀ a b c : Bool,bead a b c<8 ∧ (bead a b c=1 ∨ bead a b c%2=0) := by
    decide +kernel
  exact h _ _ _

theorem small (x : Row) (t : Nat) : item x false t<3 := by
  have h : ∀ a b c : Bool,bead a b (false && c)<3 := by decide +kernel
  exact h _ _ _

theorem decode (x : Row) (t : Nat) (d : Bool) :
    (item x d t).testBit 0=run x t 20 ∧
    (item x d t).testBit 1=(!run x t 20 && run x t 21) ∧
    (item x d t).testBit 2=(!run x t 20 && d && run x (t+11) 21) := by
  have h : ∀ a b c d : Bool,(bead a b (d && c)).testBit 0=a ∧
      (bead a b (d && c)).testBit 1=(!a && b) ∧
      (bead a b (d && c)).testBit 2=(!a && d && c) := by decide +kernel
  exact h _ _ _ _

def good (a : Nat) := a=1 ∨ a%2=0

set_option maxRecDepth 5000
set_option maxHeartbeats 20000000

private theorem triples : ∀ a b c : Fin 8,
    good a.val ∧ good b.val ∧ good c.val ∧ link a.val b.val ∧ link b.val c.val →
      let j := tripIndex (a.val+8*b.val+64*c.val)
      j<63 ∧ ∀ i q : Fin 3,
        (trip (3*i.val+q.val)).testBit j=
        (if i.val=0 then a.val else if i.val=1 then b.val else c.val).testBit q.val := by
  unfold good link
  decide +kernel

private theorem singles : ∀ a b c d e : Fin 3,
    link a.val b.val ∧ link b.val c.val ∧ link c.val d.val ∧ link d.val e.val →
      let j := fiveIndex (a.val+4*b.val+16*c.val+64*d.val+256*e.val)
      j<144 ∧ ∀ i : Fin 5,∀ q : Fin 2,
        (five (2*i.val+q.val)).testBit j=
        (if i.val=0 then a.val else if i.val=1 then b.val else if i.val=2 then c.val else
          if i.val=3 then d.val else e.val).testBit q.val := by
  unfold link
  decide +kernel

theorem firstHalf (h : Cycles x) (l : t≤3) :
    ∃ j,j<63 ∧ ∀ i<3,∀ q<3,(trip (3*i+q)).testBit j=(item x true (t+i)).testBit q := by
  obtain ⟨a,u⟩ := valid x true t
  obtain ⟨b,v⟩ := valid x true (t+1)
  obtain ⟨c,w⟩ := valid x true (t+2)
  obtain ⟨m,e⟩ := triples ⟨_,a⟩ ⟨_,b⟩ ⟨_,c⟩
    ⟨u,v,w,joined h (by omega) _,joined h (t:=t+1) (by omega) _⟩
  refine ⟨_,m,fun i y q r => ?_⟩
  rw [e ⟨i,y⟩ ⟨q,r⟩]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl

theorem lastHalf (h : Cycles x) :
    ∃ j,j<144 ∧ ∀ i<5,∀ q<2,(five (2*i+q)).testBit j=(item x false (6+i)).testBit q := by
  obtain ⟨m,e⟩ := singles ⟨_,small x 6⟩ ⟨_,small x 7⟩ ⟨_,small x 8⟩
    ⟨_,small x 9⟩ ⟨_,small x 10⟩
    ⟨joined h (t:=6) (by decide) _,joined h (t:=7) (by decide) _,
      joined h (t:=8) (by decide) _,joined h (t:=9) (by decide) _⟩
  refine ⟨_,m,fun i y q r => ?_⟩
  rw [e ⟨i,y⟩ ⟨q,r⟩]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

end Rule30.Quick.Stop.Free.Port.Lag20
