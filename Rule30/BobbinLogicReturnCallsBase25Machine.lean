import Rule30.BobbinLogicReturnCallsBase25Local

/-! A finite-state transducer scans a front stack and appends to a
pending word. At the end it reverses that word and scans again. A
finite table check accepts arbitrary choices of phases and programs,
including different controllers for an empty pending word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
open HiddenTile.Ivy.Fifo (Word)
open Tail (Program)
set_option Elab.async false
set_option maxRecDepth 24000

structure Machine (σ : Type) where
  emit : σ → Bool → Word
  step : σ → Bool → σ
  flip : σ → σ

structure Row (σ : Type) where
  state : σ
  front : Word
  pending : Word

structure Table (σ : Type) where
  entry : σ → Bool → Program
  proof : σ → Bool → Witness

variable {σ : Type} (M : Machine σ) (D : Table σ)

def done (r : Row σ) := r.front=[] ∧ r.pending=[]

instance (r : Row σ) : Decidable (done r) := by unfold done;infer_instance

def next : Row σ → Row σ
  | ⟨i,b::x,y⟩ => ⟨M.step i b,x,y++M.emit i b⟩
  | ⟨i,[],[]⟩ => ⟨i,[],[]⟩
  | ⟨i,[],b::y⟩ => ⟨M.flip i,(b::y).reverse,[]⟩

def runAt (r : Row σ) : Nat → Row σ
  | 0 => r
  | n+1 => next M (runAt r n)

theorem combine (r : Row σ) (n k : Nat) :
    runAt M r (n+k)=runAt M (runAt M r n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,runAt,ih,runAt]

def Requires (i : σ) (e : Bool) :=
  Valid (D.proof i e) e (M.emit i) (D.entry i e)
    (fun b => D.entry (M.step i b) (e && (M.emit i b).isEmpty))
    (D.entry (M.flip i) true)

def Closed := ∀i e,Requires M D i e

private theorem modes (P : Mode → Prop) :
    (∀m,P m) ↔ P none ∧ ∀b,P (some b) := by
  constructor
  · exact fun h => ⟨h none,fun b => h (some b)⟩
  rintro ⟨h,k⟩ (_|b)
  · exact h
  exact k b

local instance chooseMode (P : Mode → Prop) [DecidablePred P] :
    Decidable (∀m,P m) := decidable_of_iff _ (modes P).symm

local instance readableDec (t : Trace) (m : Mode) : Decidable (Reads t m) := by
  cases m <;> simp only [Reads,Drift.Sends] <;> infer_instance

local instance writableDec (t : Trace) (e : Bool) (m : Mode) (n : Nat) (c v : Program) :
    Decidable (Writes t e m n c v) := by
  cases e <;> simp only [Writes,Bool.false_eq_true,if_false,if_true,Drift.Sends,
    Ages.Fold.SendsTo,Ages.Fold.Same] <;> infer_instance

instance requiredDec (i : σ) (e : Bool) : Decidable (Requires M D i e) := by
  unfold Requires Valid Law
  infer_instance

def check (states : List σ) : Bool :=
  states.all fun i => decide (∀e,Requires M D i e)

theorem checked {states : List σ} (all : ∀i,i∈states) (a : check M D states=true) :
    Closed M D := by
  intro i
  exact of_decide_eq_true (List.all_eq_true.mp a i (all i))

def beginAt (r : Row σ) :=
  board (D.entry r.state r.pending.isEmpty) r.front r.pending

def checkpoint (r : Row σ) := if done r then stopped else beginAt D r

variable (h : Closed M D)
include h

theorem settle (r : Row σ) :
    ∃k,turns (beginAt D r) k=checkpoint D r := by
  by_cases g : done r
  · obtain ⟨i,x,y⟩ := r
    obtain ⟨u,v⟩ := g
    change x=[] at u
    change y=[] at v
    subst x;subst y
    exact ⟨_,(h i true).stop⟩
  exact ⟨0,by rw [checkpoint,if_neg g];rfl⟩

theorem execute (r : Row σ) :
    ∃k,0<k ∧ turns (checkpoint D r) k=checkpoint D (next M r) := by
  obtain ⟨i,_|⟨b,x⟩,y⟩ := r
  · cases y with
    | nil => exact ⟨1,by decide,rfl⟩
    | cons b y =>
      have u : ¬done (⟨i,[],b::y⟩ : Row σ) := by simp [done]
      obtain ⟨k,z⟩ := settle M D h (next M ⟨i,[],b::y⟩)
      refine ⟨span (D.proof i false) none+k,Nat.add_pos_left
        ((h i false).positive none) _,?_⟩
      rw [checkpoint,if_neg u,turns.add,←z]
      exact congrArg (fun s => turns s k) ((h i false).flip (b::y))
  have u : ¬done (⟨i,b::x,y⟩ : Row σ) := by simp [done]
  obtain ⟨k,z⟩ := settle M D h (next M ⟨i,b::x,y⟩)
  have a := h i y.isEmpty
  have g := a.consume b x y (by cases y <;> simp)
  have j : (y++M.emit i b).isEmpty=(y.isEmpty && (M.emit i b).isEmpty) := by
    cases y <;> rfl
  rw [←j] at g
  refine ⟨span (D.proof i y.isEmpty) (some b)+k,Nat.add_pos_left
    (a.positive (some b)) _,?_⟩
  rw [checkpoint,if_neg u,turns.add,←z]
  exact congrArg (fun s => turns s k) g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
