import Rule30.TrackBeaconAge
import Rule30.TrackBeaconGuard

/-! A moving reader. The initial certificate identifies the payload
and size. All subsequent steps consult raw moving sites only, retaining
address, size and payload. The travel time and the choice of sites are
computed by this external reader. -/
namespace Rule30.TrackBeacon
set_option Elab.async false
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open DoubleRelay.Bobbin
open Ruler (frame)

def board (q : Clock) (P w : Word) := q.row (age q 0 P (Weave.input w))

def clear (q : Clock) (x : Row) (k : Nat) :=
  (List.range 5).all fun i => x (pin q k i)

def head (q : Clock) (x : Row) (k : Nat) :=
  clear q x k && x (wire q k)

variable (q : Clock)

theorem alive (P u : Word) (k : Nat) :
    q.row (age q k P u) (pin q k 0)=true ↔ u≠[] := by
  rw [presence q k P u (by decide) (by omega),decide_eq_true_eq,List.length_pos_iff]

theorem clear_iff (P u : Word) (k : Nat) :
    clear q (q.row (age q k P u)) k=true ↔ 5≤u.length := by
  rw [clear,List.all_eq_true]
  simp only [List.mem_range]
  constructor
  · intro h
    by_cases e : 5≤u.length
    · exact e
    have f := h u.length (by omega)
    rw [presence q k P u (by omega) (by omega),decide_eq_true_eq] at f
    omega
  intro h i hi
  rw [presence q k P u (by omega) (by omega),decide_eq_true_eq]
  omega

theorem bit (P u : Word) (k : Nat) (g : Guard u) :
    head q (q.row (age q k P u)) k=tip u := by
  rw [head]
  by_cases e : 5≤u.length
  · rw [(clear_iff ..).mpr e,Bool.true_and,datum q k P u e]
  rw [Bool.eq_false_iff.mpr (fun f => e ((clear_iff ..).mp f)),Bool.false_and,
    g.short (by omega)]

def elapsed (q : Clock) (x : Row) (k : Nat) (P : Word) (n : Nat) :=
  let b := head q x k
  q.P*delay q k P n b (put P k b)

def count (q : Clock) (x : Row) (k : Nat) (P : Word) (n : Nat) :=
  n-1+(put P k (head q x k)).length

inductive Visit (q : Clock) (x : Row) : Nat → Nat → Word → Nat → Prop
  | start {P u : Word} (h : reads q x 0 P u=true) : Visit q x 0 0 P u.length
  | next {k t : Nat} {P : Word} {n : Nat}
      (prev : Visit q x k t P n) (live : frame x t (pin q k 0)=true) :
      Visit q x (k+1) (t+elapsed q (frame x t) k P n) P (count q (frame x t) k P n)

theorem progress (x : Row) (k : Nat) (P : Word) (n : Nat) :
    0<elapsed q x k P n := Nat.mul_pos q.positive (positive ..)

theorem march (x : Row) (a d t : Nat) (e : frame x t=q.row a) :
    frame x (t+q.P*d)=q.row (a+d) := by
  rw [q.add,←e]
  exact Ruler.add ..

variable {q} {P w Q : Word} {k t n : Nat}

theorem launch (v : Visit q (board q P w) k t Q n) :
    Valid P w k ∧ Q=P ∧ n=(queue P w k).length ∧
      frame (board q P w) t=q.row (age q k P (queue P w k)) ∧
      q.P*age q 0 P (Weave.input w)+t=q.P*age q k P (queue P w k) := by
  induction v with
  | @start Q u h =>
    rw [board,decoded] at h
    obtain ⟨_,rfl,rfl⟩ := h
    rw [first,Ruler.origin,Nat.add_zero,board]
    exact ⟨fun j e => by omega,rfl,rfl,rfl,rfl⟩
  | @next k t Q n prev live ih =>
    obtain ⟨a,rfl,rfl,e,g⟩ := ih
    rw [e,alive] at live
    obtain ⟨b,u,h⟩ := List.exists_cons_of_ne_nil live
    have f := bit q Q (queue Q w k) k (guarded Q w k)
    rw [elapsed,count,e,f,h,show tip (b::u)=b by rfl,step h]
    refine ⟨(valid ..).mpr ⟨a,live⟩,rfl,by simp,?_,?_⟩
    · rw [h] at e
      rw [march q _ _ _ _ e,travel]
    rw [h] at g
    rw [←Nat.add_assoc,g,←Nat.mul_add,travel]

theorem reaches (h : Valid P w k) : ∃t n,Visit q (board q P w) k t P n := by
  induction k with
  | zero =>
    rw [board]
    exact ⟨_,_,.start ((decoded q 0 0 P P (Weave.input w) (Weave.input w)).mpr ⟨rfl,rfl,rfl⟩)⟩
  | succ k ih =>
    obtain ⟨a,g⟩ := (valid ..).mp h
    obtain ⟨t,n,v⟩ := ih a
    refine ⟨_,_,.next v ?_⟩
    rw [(launch v).2.2.2.1,alive]
    exact g

theorem unique {t' n' : Nat} {Q' : Word}
    (v : Visit q (board q P w) k t Q n) (v' : Visit q (board q P w) k t' Q' n') :
    t=t' ∧ Q=Q' ∧ n=n' := by
  obtain ⟨_,a,b,_,e⟩ := launch v
  obtain ⟨_,a',b',_,e'⟩ := launch v'
  exact ⟨by omega,a.trans a'.symm,b.trans b'.symm⟩

end Rule30.TrackBeacon
