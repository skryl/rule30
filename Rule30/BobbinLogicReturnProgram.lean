import Rule30.BobbinLogicReturnWrite
import Rule30.TwoCM

/-! Direct compilation of bounded two-counter programs. Each remaining
budget has a triple of program words per source label. Counter data are
held once each and are absent from the triples. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
open Drift (convert)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def count : Nat → Nat
  | 0 => 0
  | n+1 => 5*count n+1

theorem value (n : Nat) : 4*count n+1=5^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,Nat.pow_succ]; omega

theorem count_inj {x y : Nat} (e : count x=count y) : x=y := by
  induction x generalizing y with
  | zero => cases y <;> simp [count] at *
  | succ x ih =>
    cases y with
    | zero => simp [count] at e
    | succ y => rw [count,count] at e;exact congrArg Nat.succ (ih (by omega))

def delay (a : Banks) : Banks :=
  ⟨convert still still a.front,convert still still a.center,convert still still a.back⟩

theorem wait (a : Banks) (x y : Nat) : turns (run (delay a) x y) 50=run a x y := by
  have f := (Drift.realizes still still a.front rfl).join (keep x)
  have g := (f.join (Drift.realizes still still a.center rfl)).join (keep y)
  exact loop (p:=0) (g.join (Drift.realizes still still a.back rfl))

variable {Q : Type}
abbrev Store (Q : Type) := Q → Banks

def encode (f : Store Q) (s : Two.Config Q) := run (f s.pc) (count s.x) (count s.y)

def insert (p : Q → Two.Instr Q) (f : Store Q) (q : Q) : Banks :=
  match p q with
  | .incX r => putLeft true (f r)
  | .incY r => putRight true (f r)
  | .decX n z => readLeft (f z) (f n)
  | .decY n z => readRight (f z) (f n)
  | .halt => delay (f q)

theorem one (p : Q → Two.Instr Q) (f : Store Q) (s : Two.Config Q) :
    turns (encode (insert p f) s) 50=encode f (Two.step p s) := by
  rcases s with ⟨q,x,y⟩
  unfold encode insert Two.step
  dsimp only
  cases p q with
  | incX r => exact writeLeft true _ _ _
  | incY r => exact writeRight true _ _ _
  | decX n z =>
    cases x with
    | zero => exact leftDigit _ _ false 0 _
    | succ x => exact leftDigit _ _ true (count x) _
  | decY n z =>
    cases y with
    | zero => exact rightDigit _ _ false _ 0
    | succ y => exact rightDigit _ _ true _ (count y)
  | halt => exact wait _ _ _

def supply (p : Q → Two.Instr Q) (f : Store Q) : Nat → Store Q
  | 0 => f
  | k+1 => insert p (supply p f k)

theorem steps (p : Q → Two.Instr Q) (f : Store Q) (s : Two.Config Q) (j k : Nat) :
    turns (encode (supply p f (j+k)) s) (50*j)=
      encode (supply p f k) (iterateSource (Two.step p) s j) := by
  induction j generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih =>
    rw [Nat.succ_add,supply,show 50*(j+1)=50+50*j by omega,turns.add,one,ih,iterateSource]

def signal : Two.Instr Q → State
  | .halt => ⟨0,[]⟩
  | _ => ⟨0,[0]⟩

def check (p : Q → Two.Instr Q) (q : Q) := finish (signal (p q))

def program (p : Q → Two.Instr Q) (k : Nat) := supply p (check p) k

def input (p : Q → Two.Instr Q) (k : Nat) (s : Two.Config Q) :=
  Energy.literal 0 (encode (program p k) s).ones

theorem installed (p : Q → Two.Instr Q) (k : Nat) (s : Two.Config Q) :
    scan 0 (input p k s)=encode (program p k) s := Energy.install ..

theorem stage (p : Q → Two.Instr Q) (s : Two.Config Q) (k j : Nat) (e : j≤k) :
    let w := input p k s
    Fifo.read w (stamp w (50*j))=
      encode (program p (k-j)) (iterateSource (Two.step p) s j) := by
  dsimp only
  rw [Fifo.exact,installed]
  have h := steps p (check p) s j (k-j)
  rw [Nat.add_sub_of_le e] at h
  exact h

theorem tested (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    turns (scan 0 (input p k s)) (50*k+50)=
      signal (p (iterateSource (Two.step p) s k).pc) := by
  have h := steps p (check p) s k 0
  rw [Nat.add_zero] at h
  rw [installed,turns.add,program,h]
  exact exit _ _ _

theorem criterion (op : Two.Instr Q) : drains (signal op) ↔ op=.halt := by
  have h : ¬drains ⟨0,[0]⟩ := by
    rintro ⟨k,e⟩
    have g : turns ⟨0,[0]⟩ k=⟨0,[0]⟩ := by
      clear e
      induction k with
      | zero => rfl
      | succ k ih => rw [turns,ih];rfl
    rw [g] at e
    contradiction
  cases op <;> simp [signal,h]
  exact ⟨0,rfl⟩

theorem bounded (p : Q → Two.Instr Q) (s : Two.Config Q) (k : Nat) :
    (∃t,line source (input p k s) t=[]) ↔
      Two.stopped p (iterateSource (Two.step p) s k) := by
  rw [Fifo.halt,Depth.drop _ (50*k+50),tested,criterion]
  rfl

theorem budgets (p : Q → Two.Instr Q) (s : Two.Config Q) :
    (∃k t,line source (input p k s) t=[]) ↔ Halts (Two.step p) (Two.stopped p) s :=
  exists_congr (bounded p s)

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) :
    (∃k t,line source (input (Two.CM.program p) k (Two.CM.start p s)) t=[]) ↔
      Two.CM.Terminates p s :=
  (budgets _ _).trans ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
