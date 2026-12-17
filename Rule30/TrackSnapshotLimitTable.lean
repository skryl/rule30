import Rule30.TrackSnapshotLimit
import Rule30.TrackPairReadSnapshotTheorem

/-! For a fixed reader, a finite table decides reachability at and after
any listening date, and whether there are arbitrarily late readings.
The proof selects the table classically. It gives no algorithm to
extract its entries uniformly from the reader. The lookups themselves
use just finite data and the initial trimmed word. -/
namespace Rule30.TrackSnapshotLimit
open Rotor.Front.Pair.Compass
open TrackPairRead.Snapshot (rightmost)
open TrackPairRead.Snapshot.Width
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- Allow the empty support as well. -/
def initial : Option Seed → Row
  | none => fun _ => false
  | some s => s.row

def newestBits : Option Seed → Nat → List Bool
  | none, _ => []
  | some s, t => bits s t

theorem emptyRun (t : Nat) : run (initial none) t=initial none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

theorem trimmed (s : Option Seed) (t : Nat) :
    let x := run (initial s) t
    (x=(fun _ => false) ∧ newestBits s t=[]) ∨
    ∃ a b, Center.Edge x a ∧ rightmost x b ∧ newestBits s t=crop x a b := by
  cases s with
  | none => exact .inl ⟨emptyRun t,rfl⟩
  | some s => exact .inr ⟨_,_,(extremes s t).1,(extremes s t).2,rfl⟩

theorem least (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ k, P k ∧ ∀ n, n<k → ¬P n := by
  obtain ⟨m,h⟩ := h
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases y : ∃n,n<m ∧ P n
    · obtain ⟨n,a,b⟩ := y
      exact ih n a b
    exact ⟨m,h,fun n a b => y ⟨n,a,b⟩⟩

/-- Every row with bounded support, regardless of any outside padding,
is represented. No limitation on the span or the interior bits. -/
theorem covers (x : Row) (h : ∃ a b : Int, ∀ i, x i=true → a≤i ∧ i≤b) :
    ∃ s : Option Seed, initial s=x := by
  obtain ⟨a,b,out⟩ := h
  by_cases e : ∃ i, x i=true
  · obtain ⟨i,y⟩ := e
    obtain ⟨l,r⟩ := out i y
    obtain ⟨u,w,j⟩ := least (fun n => x (a+n)=true)
      ⟨(i-a).toNat,by dsimp only; rwa [show a+↑(i-a).toNat=i by omega]⟩
    obtain ⟨v,z,k⟩ := least (fun n => x (b-n)=true)
      ⟨(b-i).toNat,by dsimp only; rwa [show b-↑(b-i).toNat=i by omega]⟩
    have low : Center.Edge x (a+u) := by
      refine ⟨w,?_⟩
      intro f g
      cases q : x f with
      | false => rfl
      | true =>
        have := (out f q).1
        exact False.elim (j (f-a).toNat (by omega)
          (by rwa [show a+↑(f-a).toNat=f by omega]))
    have high : rightmost x (b-v) := by
      refine ⟨z,?_⟩
      intro f g
      cases q : x f with
      | false => rfl
      | true =>
        have := (out f q).2
        exact False.elim (k (b-f).toNat (by omega)
          (by rwa [show b-↑(b-f).toNat=f by omega]))
    exact ⟨some ⟨x,_,_,low,high⟩,rfl⟩
  refine ⟨none,?_⟩
  funext i
  cases q : x i with
  | false => rfl
  | true => exact False.elim (e ⟨i,q⟩)

/-- A class contains a positive sample at a width of at least n. -/
def Beyond (B : Nat) (D : List Bool → Bool)
    (a : Fin (2^B)) (b : Fin (2*period B)) (n : Nat) : Prop :=
  ∃ (y : Seed) (t : Nat), key B (bits y 0)=a ∧ phase B (bits y 0)=b ∧
    n≤(bits y t).length ∧ D (bits y t)=true

variable {B : Nat} {D : List Bool → Bool}

theorem down (a : Fin (2^B)) (b : Fin (2*period B)) (m n : Nat) (l : m≤n)
    (h : Beyond B D a b n) : Beyond B D a b m := by
  obtain ⟨y,t,u,v,g,w⟩ := h
  exact ⟨y,t,u,v,Nat.le_trans l g,w⟩

theorem reach (d : Bounded B D) (s : Seed) (k : Nat) :
    (∃ t, k≤t ∧ D (bits s t)=true) ↔
      Beyond B D (key B (bits s 0)) (phase B (bits s 0)) ((bits s 0).length+2*k) := by
  constructor
  · rintro ⟨t,l,h⟩
    exact ⟨s,t,rfl,rfl,by rw [growth s t];omega,h⟩
  rintro ⟨y,t,a,b,g,w⟩
  obtain ⟨u,l,h⟩ := synchronize d a.symm b.symm t (by omega)
  rw [growth s u] at l
  exact ⟨u,by omega,h.trans w⟩

theorem late (d : Bounded B D) (s : Seed) :
    (∀ k, ∃ t, k<t ∧ D (bits s t)=true) ↔
      (∀ n, Beyond B D (key B (bits s 0)) (phase B (bits s 0)) n) := by
  constructor
  · intro h n
    exact down _ _ _ _ (by omega) ((reach d s (n+1)).mp (h n))
  intro h k
  exact (reach d s (k+1)).mpr (h _)

/-- None denotes the unbounded case. Otherwise the entry is the
first width beyond which no hit in this class is possible. -/
def allowed : Option Nat → Nat → Bool
  | none, _ => true
  | some k, n => decide (n<k)

theorem classify (a : Fin (2^B)) (b : Fin (2*period B)) :
    ∃ c : Option Nat, (∀ n, allowed c n=true ↔ Beyond B D a b n) ∧
      (c.isNone=true ↔ ∀ n, Beyond B D a b n) := by
  by_cases e : ∀ n, Beyond B D a b n
  · exact ⟨none,fun n => ⟨fun _ => e n,fun _ => rfl⟩,⟨fun _ => e,fun _ => rfl⟩⟩
  obtain ⟨k,h,u⟩ := least (fun n => ¬Beyond B D a b n) (Classical.not_forall.mp e)
  refine ⟨some k,?_,by simp [e]⟩
  intro n
  simp only [allowed,decide_eq_true_eq]
  constructor
  · intro l
    exact Classical.byContradiction (u n l)
  intro g
  exact Nat.lt_of_not_ge fun l => h (down a b k n l g)

/-- Pure finite data. No functions of the reader or seed are stored. -/
structure Table (B : Nat) where
  empty : Bool
  entries : Vector (Vector (Option Nat) (2*period B)) (2^B)

def entry (A : Table B) (w : List Bool) : Option Nat :=
  A.entries[(key B w).val][(phase B w).val]

def after (A : Table B) (w : List Bool) (k : Nat) : Bool :=
  if w.isEmpty then A.empty else allowed (entry A w) (w.length+2*k)

def recurring (A : Table B) (w : List Bool) : Bool :=
  if w.isEmpty then A.empty else (entry A w).isNone

/-- For each fixed bounded-window reader, one finite table decides its
entire family of reachability questions, including arbitrarily late
acceptance. Set k to zero for ordinary reachability. -/
theorem finiteDecision (d : Bounded B D) :
    ∃ A : Table B, ∀ s : Option Seed,
      (∀ k, after A (newestBits s 0) k=true ↔ ∃ t, k≤t ∧ D (newestBits s t)=true) ∧
      (recurring A (newestBits s 0)=true ↔ ∀ k, ∃ t, k<t ∧ D (newestBits s t)=true) := by
  let cellOf (a : Fin (2^B)) (b : Fin (2*period B)) :=
    Classical.choose (classify (D:=D) a b)
  let A : Table B := ⟨D [],Vector.ofFn fun a => Vector.ofFn fun b => cellOf a b⟩
  have atWord (w : List Bool) : entry A w=cellOf (key B w) (phase B w) := by
    simp only [entry,A,Vector.getElem_ofFn]
  refine ⟨A,?_⟩
  rintro (_|s)
  · simp only [newestBits,after,recurring,List.isEmpty_nil,if_true]
    constructor
    · intro k
      exact ⟨fun h => ⟨k,Nat.le_refl _,h⟩,fun ⟨_,_,h⟩ => h⟩
    exact ⟨fun h k => ⟨k+1,Nat.lt_succ_self _,h⟩,fun h => (h 0).choose_spec.2⟩
  have live : (bits s 0).isEmpty=false := by
    have := positive s 0
    cases h : bits s 0 with
    | nil => simp [h] at this
    | cons => rfl
  have spec := Classical.choose_spec (classify (D:=D) (key B (bits s 0)) (phase B (bits s 0)))
  simp only [newestBits,after,recurring,live,Bool.false_eq_true,if_false,atWord]
  exact ⟨fun k => (spec.1 _).trans (reach d s k).symm,spec.2.trans (late d s).symm⟩

end Rule30.TrackSnapshotLimit
