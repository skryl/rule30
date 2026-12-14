import Rule30.WatchHeadSlotsGate

/-!
The flag is a literal zero test of the difference. In the first
46 ticks of *each* visit it selects a write to A or B. At equality
the new A says whether the next free index is one or larger.
-/
namespace Rule30.HeadSlots
open HeadRates (shift)
open HeadContact (Train)
open Ruler (frame)

def flag (t : Nat) := decide (t%2=1)
def left (t : Nat) := decide (2≤t%4)
def right (t : Nat) := decide (1≤t%4 ∧ t%4≤2)
def third (t : Nat) := decide (2≤t%8 ∧ t%8≤5)

theorem table (t : Nat) :
    flag (t+1)=(!flag t) ∧ left (t+1)=(left t ^^ flag t) ∧
    right (t+1)=(right t ^^ (!flag t)) ∧
    third (t+1)=(third t ^^ right t ^^ (left t && !flag t)) := by
  have q : ∀ u : Fin 8,
      flag (u.val+1)=(!flag u.val) ∧ left (u.val+1)=(left u.val ^^ flag u.val) ∧
      right (u.val+1)=(right u.val ^^ (!flag u.val)) ∧
      third (u.val+1)=(third u.val ^^ right u.val ^^ (left u.val && !flag u.val)) := by
    decide +kernel
  have a := q ⟨t%8,by omega⟩
  dsimp only [flag,left,right,third] at *
  rwa [show t%8%2=t%2 by omega,show t%8%4=t%4 by omega,show t%8%8=t%8 by omega,
    show (t%8+1)%2=(t+1)%2 by omega,show (t%8+1)%4=(t+1)%4 by omega,
    show (t%8+1)%8=(t+1)%8 by omega] at a

theorem one (n t : Nat) : (train n).phase (t+1)=frame ((train n).phase t) 46 := by
  rw [Train.phase_add,Nat.mul_one]
  rfl

theorem display (n t : Nat) :
    let x := (train n).phase t
    x 27=flag t ∧ x 25=left t ∧ x 26=right t ∧ x 24=third t := by
  induction t with
  | zero => rw [Train.zero];exact ⟨rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    have a := block (panel n t).1
    dsimp only at ih ⊢
    rw [one,a.flag,a.left,a.right,a.reply,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    obtain ⟨z,b,c,d⟩ := table t
    exact ⟨z.symm,b.symm,c.symm,d.symm⟩

variable {x : Row} {r n : Nat} {s : State}

theorem Engine.flag (h : Engine x r n s) : shift x r 27=s.zero := by
  rw [h.exactRow,(display _ _).1,HeadSlots.flag,State.zero]
  obtain ⟨m,a⟩ := h.valid.factor
  rw [a]
  cases s.gap with
  | zero => simp
  | succ d =>
    rw [Nat.pow_succ,show 2^d*2*(2*m+1)=2*(2^d*(2*m+1)) by
      rw [Nat.mul_comm (2^d) 2,Nat.mul_assoc],decide_eq_false (by omega),
      decide_eq_false (by omega)]

theorem Engine.act (h : Engine x r n s) :
    let y := shift x r
    let z := frame y 46
    y 27=decide (s.u n=s.v n) ∧ z 25=(y 25 ^^ y 27) ∧
      z 26=(y 26 ^^ (!y 27)) ∧ z 27=(!y 27) ∧ z 24=(y 24 ^^ (y 26 && y 27)) := by
  have a := block h.panel.1
  refine ⟨h.flag.trans h.valid.identity.2,a.left,a.right,a.flag,?_⟩
  dsimp only
  rw [a.reply,←h.panel.2]
  cases shift x r 24 <;> cases shift x r 25 <;> cases shift x r 26 <;> decide

theorem Engine.left (h : Engine x r n s) (e : 0<s.gap) :
    shift x r 25=decide (s.gap=1) := by
  rw [h.exactRow,(display _ _).2.1,HeadSlots.left]
  obtain ⟨m,a⟩ := h.valid.factor
  rw [a,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  cases hg : s.gap with
  | zero => omega
  | succ d =>
    cases d with
    | zero => simp;omega
    | succ d =>
      rw [show 2^(d+1+1)*(2*m+1)=4*(2^d*(2*m+1)) by
        rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc 4,Nat.mul_assoc (2^d) 2,
          show (2:Nat)*2=4 by decide,Nat.mul_comm (2^d)]]
      omega

theorem Engine.choice (h : Engine x r n s) (e : s.gap=0) :
    let y := shift x r
    let z := frame y 46
    z 25=(!y 25) ∧ z 26=y 26 ∧ z 25=z 26 ∧
      z 25=decide (free s.slots=1) ∧ z 27=false := by
  have f := h.valid.limit
  have d := (h.valid.issue e).2.1
  have g := h.step.left (by omega)
  rw [d,show s.ticks=46 by simp [State.ticks,State.blocks,e],
    Int.natCast_add,←HeadEquity.cross] at g
  have a := block h.panel.1
  have b := h.flag
  rw [State.zero,decide_eq_true e] at b
  dsimp only
  rw [a.left,a.right,a.flag,b]
  have p := h.panel.2
  rw [b] at p
  rw [a.left,b] at g
  refine ⟨by simp,by simp,?_,g,rfl⟩
  exact (show ∀ a b : Bool, (a ^^ b)=true → (a ^^ true)=(b ^^ (!true)) by decide) _ _ p

end Rule30.HeadSlots
