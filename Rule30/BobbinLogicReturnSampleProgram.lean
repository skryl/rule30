import Rule30.BobbinLogicReturnSampleQuick

/-! A finite test per source label. Each label may choose its own
write phase, words, register units and two positive sweep counts.
The test checks the entire queue at each destination. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Sample
set_option Elab.async false

variable {Q : Type}

structure Store (Q : Type) where
  frame : Q → Frame
  delay : Q → Bool → Nat

def Store.state (f : Store Q) (s : Two.Config Q) := (f.frame s.pc).load s.x s.y

def Store.time (f : Store Q) (q : Q) (positive : Bool := false) :=
  f.delay q positive + 1

def Frame.present (a : Frame) :=
  decide (a.left++a.middle++a.right≠[])

theorem Frame.present_at {a : Frame} (h : a.present=true) (x y : Nat) :
    (a.load x y).ones≠[] := by
  simp only [present,decide_eq_true_eq,ne_eq,List.append_eq_nil_iff] at h
  intro e
  simp only [load,List.append_eq_nil_iff] at e
  exact h ⟨⟨e.1.1.1.1,e.1.1.2⟩,e.2⟩

theorem fast {a b : Frame} {h : Nat} :
    quick a b h=true ↔ ∀x y,turns (a.load x y) h=b.load x y := by
  rw [quick_eq,checked]

def ok (f : Store Q) (q : Q) : Two.Instr Q → Bool
  | .halt => quick (f.frame q) blank (f.time q)
  | .incX r => (f.frame q).present && quick (f.frame q) (f.frame r).moreX (f.time q)
  | .incY r => (f.frame q).present && quick (f.frame q) (f.frame r).moreY (f.time q)
  | .decX n z => (f.frame q).present &&
    (quick (f.frame q).zeroX (f.frame z).zeroX (f.time q) &&
     quick (f.frame q).moreX (f.frame n) (f.time q true))
  | .decY n z => (f.frame q).present &&
    (quick (f.frame q).zeroY (f.frame z).zeroY (f.time q) &&
     quick (f.frame q).moreY (f.frame n) (f.time q true))

def Valid (f : Store Q) (p : Q → Two.Instr Q) := ∀q,ok f q (p q)=true

variable {f : Store Q} {p : Q → Two.Instr Q}

theorem halt (h : Valid f p) (s : Two.Config Q) (g : Two.stopped p s) :
    drains (f.state s) := by
  have a := h s.pc
  unfold Two.stopped at g
  rw [g,ok,fast] at a
  exact ⟨f.time s.pc,by rw [Store.state,a,blank_eq]⟩

def Advances (f : Store Q) (s t : Two.Config Q) :=
  (f.state s).ones≠[] ∧ ∃k,0<k ∧ turns (f.state s) k=f.state t

theorem live (h : Valid f p) (s : Two.Config Q) (g : ¬ Two.stopped p s) :
    Advances f s (Two.step p s) := by
  rcases s with ⟨q,x,y⟩
  have a := h q
  unfold Two.stopped at g
  unfold Advances Store.state Two.step
  dsimp only at *
  cases z : p q with
  | halt => exact False.elim (g z)
  | incX r =>
    rw [z,ok,Bool.and_eq_true,fast] at a
    exact ⟨Frame.present_at a.1 _ _,f.time q,Nat.zero_lt_succ _,
      (a.2 x y).trans (Frame.moreX_eq ..)⟩
  | incY r =>
    rw [z,ok,Bool.and_eq_true,fast] at a
    exact ⟨Frame.present_at a.1 _ _,f.time q,Nat.zero_lt_succ _,
      (a.2 x y).trans (Frame.moreY_eq ..)⟩
  | decX n r =>
    rw [z,ok,Bool.and_eq_true,Bool.and_eq_true,fast,fast] at a
    refine ⟨Frame.present_at a.1 _ _,?_⟩
    cases x with
    | zero =>
      have e := a.2.1 0 y
      rw [Frame.zeroX_eq,Frame.zeroX_eq] at e
      exact ⟨_,Nat.zero_lt_succ _,e⟩
    | succ x =>
      have e := a.2.2 x y
      rw [Frame.moreX_eq] at e
      exact ⟨_,Nat.zero_lt_succ _,e⟩
  | decY n r =>
    rw [z,ok,Bool.and_eq_true,Bool.and_eq_true,fast,fast] at a
    refine ⟨Frame.present_at a.1 _ _,?_⟩
    cases y with
    | zero =>
      have e := a.2.1 x 0
      rw [Frame.zeroY_eq,Frame.zeroY_eq] at e
      exact ⟨_,Nat.zero_lt_succ _,e⟩
    | succ y =>
      have e := a.2.2 x y
      rw [Frame.moreY_eq] at e
      exact ⟨_,Nat.zero_lt_succ _,e⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Sample
