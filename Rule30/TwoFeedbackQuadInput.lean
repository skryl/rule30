import Rule30.TwoFeedbackQuad

/-!
A finite-patch initialization for all X,Y. The optional live high
bit changes Y by two without changing the unary tracks. The six
source instructions make the zero exit refill through three INCs.
-/
namespace Rule30.Two.Feedback.Quad
open Recurrent Recurrent.Line

theorem tail (qs : Pad.Letters) : Tail (load qs ground) (42*qs.length) := by
  induction qs with
  | nil => exact fun _ _ => rfl
  | cons q qs ih =>
    have s : (Routing.Op.mk 13 19 (head q).bits (head q).cut).Safe := by
      have h := safe_head q
      rcases q with ⟨u,v⟩
      cases v <;> exact h
    rw [List.length_cons,show 42*(qs.length+1)=42*qs.length+41+1 by omega]
    have v := op_tail (clock_tail ih 41) s
    rw [load,control]
    have eq : Routing.Op.mk 13 19 (head q).bits (head q).cut=head q := by
      unfold head
      split <;> rfl
    rwa [eq] at v

def span (w : List Bool) := 272+12238*(42*(letters (args w).1 (args w).2.1).length)

def row (w : List Bool) :=
  Feedback.seed (load (letters (args w).1 (args w).2.1) ground) (args w).2.2

def encoding := patch Feedback.period (fun w => -↑(span w)) (fun w => span w+102) row

theorem encoding_row (w : List Bool) : encoding.row w=row w := by
  apply patched
  · intro i hi
    have h := tail (letters (args w).1 (args w).2.1)
    simp only [span] at hi ⊢
    rw [row,Feedback.seed,if_pos (by omega),h i (by omega),ground,if_pos (by omega)]
    simp only [Period.read,Feedback.period,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  · intro i hi
    rw [row,Feedback.seed,if_neg (by omega),if_neg (by omega)]

theorem launch (x h : Nat) (b : Bool) :
    Ready (encoding.row (input x h b)) ground x h (if b then 2 else 0) := by
  rw [encoding_row,row,args_input]
  cases b <;> exact ⟨start _ _,Or.inr rfl⟩

inductive PC where
  | testX | testY | fill1 | fill2 | fill3 | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .testX => .decX .testY .stop
  | .testY => .decY .testX .fill1
  | .fill1 => .incY .fill2
  | .fill2 => .incY .fill3
  | .fill3 => .incY .testX
  | .stop => .halt

def source (x y : Nat) : Config PC := ⟨.testX,x,y⟩

theorem one_lap (x y : Nat) :
    iterateSource (Two.step program) (source (x+1) y) (if y=0 then 5 else 2)=
      source x (action y) := by cases y <;> rfl

inductive View : Config PC → Row → Prop where
  | launch {r x h l} (a : Ready r ground x h l) : View (source x (amount h l)) r
  | test {r x h l} (a : Ready r ground (x+1) h l) :
      View ⟨.testY,x,amount h l⟩ (run r 1)
  | fill1 {r x} (a : Ready r ground (x+1) 0 0) : View ⟨.fill1,x,0⟩ (run r 201)
  | fill2 {r x} (a : Ready r ground (x+1) 0 0) : View ⟨.fill2,x,1⟩ (run r 202)
  | fill3 {r x} (a : Ready r ground (x+1) 0 0) : View ⟨.fill3,x,2⟩ (run r 203)
  | stop {r h l} (a : Ready r ground 0 h l) : View ⟨.stop,0,amount h l⟩ (run r 1)

theorem init (x y : Nat) : View (source x y) (encoding.row (input x y false)) :=
  .launch (launch x y false)

private theorem same (r : Row) (t u : Nat) : change (run r t) u 0=run r (t+u) := by
  funext i
  simp [change,run_add]

private theorem done (r : Row) (t u : Nat) (e : t+u=546) :
    change (run r t) u 252=frame r 42 := by
  funext i
  rw [change,← run_add,e]
  rfl

theorem View.step {c : Config PC} {r : Row} (v : View c r) (ok : ¬stopped program c) :
    ∃ t d : Nat, 0<t ∧ t≤545 ∧ (d=0 ∨ d=252) ∧
      View (Two.step program c) (change r t d) := by
  cases v with
  | @launch r x h l a =>
    refine ⟨1,0,by decide,by decide,Or.inl rfl,?_⟩
    have e : change r 1 0=run r 1 := by funext i;simp [change]
    rw [e]
    cases x with
    | zero => exact .stop a
    | succ x =>
      simp only [Two.step,source,program,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact .test a
  | @test r x h l a =>
    simp only [Two.step,program]
    by_cases z : amount h l=0
    · rw [if_pos z,z]
      have p : h=0 ∧ l=0 := by
        unfold amount at z
        exact ⟨by omega,Fin.ext (show l.val=0 by omega)⟩
      obtain ⟨rfl,rfl⟩ := p
      refine ⟨200,0,by decide,by decide,Or.inl rfl,?_⟩
      rw [same]
      exact .fill1 a
    rw [if_neg z]
    refine ⟨545,252,by decide,by decide,Or.inr rfl,?_⟩
    have g := (balance h l a.valid).2.2.2.1
    rw [action,if_neg z] at g
    rw [done _ _ _ (by decide),← g]
    exact .launch a.next
  | @fill1 r x a =>
    refine ⟨1,0,by decide,by decide,Or.inl rfl,?_⟩
    rw [same];exact .fill2 a
  | @fill2 r x a =>
    refine ⟨1,0,by decide,by decide,Or.inl rfl,?_⟩
    rw [same];exact .fill3 a
  | @fill3 r x a =>
    refine ⟨343,252,by decide,by decide,Or.inr rfl,?_⟩
    rw [done _ _ _ (by decide)]
    exact .launch a.next
  | stop _ => exact False.elim (ok rfl)

end Rule30.Two.Feedback.Quad
