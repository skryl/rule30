import Rule30.BobbinLogicReturnCyclerTwinClosure

/-! For a fixed loader, period, and radix, the complete reachable
live-frame search terminates. The depth parameter only covers a
finite state graph. No bound on the number of simulated moves or
on the literal lengths of proposed live control words is used. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Turing
set_option Elab.async false

def blankFrame : Frame := ⟨[],[],[],[],[]⟩

variable {n : Nat} {p : Table (Fin n)} {u : Program (Fin n)} {s : Fin n} {l : Loader}

def clipped (p : Table (Fin n)) (u : Program (Fin n)) (i : Fin n) (b : Bool) :=
  if (p i b).isSome then normalize (u.layout i b) else blankFrame

theorem liveLike {i : Fin n} {b : Bool} (e : (p i b).isSome=true) :
    Like (clipped p u i b) (u.layout i b) := by
  rw [clipped,e,if_pos rfl]
  exact equivalent _

theorem clip (a : passes p u) : passes p {u with layout := clipped p u} := by
  refine ⟨a.1,a.2.1,fun i b => ?_⟩
  have e := a.2.2 i b
  unfold instruction at e ⊢
  cases g : p i b with
  | none => exact True.intro
  | some d =>
    rw [g] at e
    intro r v
    have t := e r v
    have h : Like (clipped p u i b) (u.layout i b) := liveLike (by rw [g];rfl)
    cases dir : d.left <;>
      simp only [branch,dir,Bool.false_eq_true,if_false,if_true] at t ⊢ <;>
      exact t.replace (h.adjust _ _ _ _) (fun k => (liveLike k).adjust _ _ _ _)

theorem clipStart (e : prepared p u s l) : prepared p {u with layout := clipped p u} s l :=
  fun b => (e b).replace (Like.refl _) (fun k => liveLike k)

def arrays {α : Type} (w : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | k+1 => (arrays w k).flatMap fun t => w.map fun a => Fin.cases (motive:=fun _ => α) a t

theorem allArrays {α : Type} {w : List α} {t : Fin n → α} (e : ∀i,t i∈w) :
    t∈arrays w n := by
  induction n with
  | zero =>
    rw [arrays,List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [arrays]
    refine List.mem_flatMap.mpr ⟨fun i => t i.succ,ih (fun i => e _),?_⟩
    refine List.mem_map.mpr ⟨t 0,e _,?_⟩
    funext i
    cases i using Fin.cases <;> rfl

def tests (p : Table (Fin n)) (s : Fin n) (l : Loader) (k h : Nat)
    (f : Fin n → Bool → Frame) :=
  passes p ⟨k,h,f⟩ ∧ prepared p ⟨k,h,f⟩ s l

instance (p : Table (Fin n)) (s : Fin n) (l : Loader) (k h : Nat) (f : Fin n → Bool → Frame) :
    Decidable (tests p s l k h f) := by unfold tests;infer_instance

def search (p : Table (Fin n)) (s : Fin n) (l : Loader) (k h depth : Nat) : Bool :=
  let choices := arrays (blankFrame::pool k h l depth) n
  choices.any fun a => choices.any fun b =>
    decide (tests p s l k h (fun i x => if x then b i else a i))

theorem finite {depth : Nat} (g : covers p s depth) (l : Loader) (k h : Nat) :
    search p s l k h depth=true ↔ ∃f, tests p s l k h f := by
  unfold search
  dsimp only
  constructor
  · intro a
    obtain ⟨u,_,b⟩ := List.any_eq_true.mp a
    obtain ⟨v,_,e⟩ := List.any_eq_true.mp b
    exact ⟨_,of_decide_eq_true e⟩
  · rintro ⟨f,a,e⟩
    let u : Program (Fin n) := ⟨k,h,f⟩
    have row (b : Bool) :
        (fun i => clipped p u i b) ∈ arrays (blankFrame::pool k h l depth) n := by
      apply allArrays
      intro i
      unfold clipped
      split
      · rename_i high
        exact List.mem_cons_of_mem _ (included a e (g i b high) high)
      · exact List.mem_cons_self ..
    refine List.any_eq_true.mpr ⟨_,row false,List.any_eq_true.mpr ⟨_,row true,?_⟩⟩
    apply decide_eq_true
    have q : (fun i x => if x then clipped p u i true else clipped p u i false)
        =clipped p u := by funext i x;cases x <;> rfl
    rw [q]
    exact ⟨clip a,clipStart e⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
