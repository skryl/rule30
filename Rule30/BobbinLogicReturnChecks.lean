import Rule30.BobbinLogicReturnProgram

/-! Exact interface for cyclic program words. These obligations concern
the two register boundaries and the three control words separately.
No size or depth bound on either counter occurs in a check. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Cycle
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false

structure Paths where
  a : Tape
  b : Tape
  c : Tape
  d : Tape
  e : Tape
  f : Tape

def incX : Paths := ⟨still,grow,grow,still,still,still⟩
def incY : Paths := ⟨still,still,still,grow,grow,still⟩
def decX (b : Bool) : Paths :=
  ⟨caller.trace b,operand.trace b,reply.trace b,(spare false).trace b,
   (spare false).trace b,reply.trace b⟩
def decY (b : Bool) : Paths :=
  ⟨caller.trace b,(spare true).trace b,(spare true).trace b,operand.trace b,
   reply.trace b,reply.trace b⟩
def stop : Paths := ⟨still,clear,clear,clear,clear,still⟩

def send (p : Paths) (u v : Banks) :=
  Sends p.a u.front p.b v.front ∧ Sends p.c u.center p.d v.center ∧
    Sends p.e u.back p.f v.back

def test (p : Paths) (u v : Banks) :=
  Reel.check p.a u.front p.b v.front && Reel.check p.c u.center p.d v.center &&
    Reel.check p.e u.back p.f v.back

theorem check {s t u v : Tape} : Reel.check s u t v=true ↔ Sends s u t v := by
  refine ⟨Reel.sound,?_⟩
  induction s generalizing u t with
  | nil =>
    rintro ⟨rfl,rfl⟩
    simp [Reel.check,Action.act,Action.below]
  | cons i s ih =>
    rintro ⟨rfl,e⟩
    rw [Action.act,Reel.check,Exact.sendFast.eq,Bool.and_eq_true]
    exact ⟨beq_self_eq_true _,ih ⟨rfl,e⟩⟩

theorem accepts (p : Paths) (u v : Banks) : test p u v=true ↔ send p u v := by
  simp only [test,send,Bool.and_eq_true,check,and_assoc]

theorem send.body {p : Paths} {u v : Banks} {x y m n : Nat}
    (h : send p u v) (l : Sends p.b (ticks 0 x) p.c (ticks 0 m))
    (r : Sends p.d (ticks 0 y) p.e (ticks 0 n)) :
    Sends p.a (body u x y) p.f (body v m n) :=
  (((h.1.join l).join h.2.1).join r).join h.2.2

def xmark (v : Banks) : Banks := {v with center:=0::v.center}
def ymark (v : Banks) : Banks := {v with back:=0::v.back}
def zero : Banks := ⟨[],[],[]⟩

theorem incLeft {u v : Banks} (h : send incX u (xmark v)) (x y : Nat) :
    turns (run u x y) 50=run v (5*x+1) y := by
  have e := h.body (times x) (keep y)
  have m : body (xmark v) (5*x) y=body v (5*x+1) y := by
    simp only [body,xmark,Reel.ticks_add,List.append_assoc]
    rfl
  rw [m] at e
  exact loop (p:=0) e

theorem incRight {u v : Banks} (h : send incY u (ymark v)) (x y : Nat) :
    turns (run u x y) 50=run v x (5*y+1) := by
  have e := h.body (keep x) (times y)
  have m : body (ymark v) x (5*y)=body v x (5*y+1) := by
    simp only [body,ymark,Reel.ticks_add,List.append_assoc]
    rfl
  rw [m] at e
  exact loop (p:=0) e

theorem decLeft {u v : Banks} {b : Bool} (h : send (decX b) u v) (x y : Nat) :
    turns (run u (5*x+b.toNat) y) 50=run v x y :=
  fifty (h.body (active b x) (passive false b y))

theorem decRight {u v : Banks} {b : Bool} (h : send (decY b) u v) (x y : Nat) :
    turns (run u x (5*y+b.toNat)) 50=run v x y :=
  fifty (h.body (passive true b x) (active b y))

theorem quit {u : Banks} (h : send stop u zero) (x y : Nat) :
    turns (run u x y) 50=⟨0,[]⟩ :=
  loop (p:=0) (h.body (m:=0) (n:=0) (empty x) (empty y))

variable {Q : Type}

def ok (f : Store Q) (q : Q) : Two.Instr Q → Bool
  | .incX t => test incX (f q) (xmark (f t))
  | .incY t => test incY (f q) (ymark (f t))
  | .decX n z => test (decX false) (f q) (f z) && test (decX true) (f q) (f n)
  | .decY n z => test (decY false) (f q) (f z) && test (decY true) (f q) (f n)
  | .halt => test stop (f q) zero

def Valid (p : Q → Two.Instr Q) (f : Store Q) := ∀ q, ok f q (p q)=true

theorem advance {p : Q → Two.Instr Q} {f : Store Q} (h : Valid p f) (s : Two.Config Q) :
    turns (encode f s) 50=
      match p s.pc with
      | .halt => ⟨0,[]⟩
      | _ => encode f (Two.step p s) := by
  rcases s with ⟨q,x,y⟩
  have v := h q
  unfold Two.step encode
  dsimp only
  cases g : p q with
  | incX r =>
    rw [g,ok,accepts] at v
    exact incLeft v _ _
  | incY r =>
    rw [g,ok,accepts] at v
    exact incRight v _ _
  | decX n z =>
    rw [g,ok,Bool.and_eq_true,accepts,accepts] at v
    cases x with
    | zero => exact decLeft v.1 0 _
    | succ x => exact decLeft v.2 (count x) _
  | decY n z =>
    rw [g,ok,Bool.and_eq_true,accepts,accepts] at v
    cases y with
    | zero => exact decRight v.1 _ 0
    | succ y => exact decRight v.2 _ (count y)
  | halt =>
    rw [g,ok,accepts] at v
    exact quit v _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Cycle
