import Rule30.TrackBeaconWord
import Rule30.DoubleRelayBobbinTrackShape
import Rule30.HiddenTileIvyTape

/-! Four trailing zero commands are available on the eight-rule
source itself. This also covers every partial-record tape between
the boundaries of the substitution sweeps. -/
namespace Rule30.TrackBeacon
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (line tick cursor takeOne)

def Guard : Word → Prop
  | [] => True
  | b::v => (b=true → 4≤v.length) ∧ Guard v

theorem Guard.join {u v : Word} (a : Guard u) (b : Guard v) : Guard (u++v) := by
  induction u with
  | nil => exact b
  | cons c u ih =>
    rw [List.cons_append,Guard,List.length_append]
    exact ⟨fun h => Nat.le_trans (a.1 h) (Nat.le_add_right ..),ih a.2⟩

theorem Guard.concat (f : Bool → Word) (h : ∀b,Guard (f b)) (w : Word) :
    Guard (w.flatMap f) := by
  induction w with
  | nil => exact True.intro
  | cons b w ih =>
    rw [List.flatMap_cons]
    exact (h b).join ih

theorem entered (w : Word) : Guard (Weave.input w) := by
  apply Guard.concat
  intro b
  cases b <;> simp [Weave.letter,Guard]

theorem rule (P : Word) (k : Nat) :
    Guard (HiddenTile.Ivy.Fifo.table (Shape.table P) k) := by
  have all (v : Word) (h : v∈Shape.appendants P) : Guard v := by
    rw [Shape.fixed] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try simp [Guard]
    exact (Guard.concat Shape.bit (by intro b;cases b <;> simp [Shape.bit,Guard]) P).join
      (by simp [Guard])
  exact all _ (List.mem_ofFn.mpr ⟨cursor (Shape.table P) k,rfl⟩)

def queue (P w : Word) (k : Nat) := line (Shape.table P) (Weave.input w) k

def put (P : Word) (k : Nat) (b : Bool) :=
  if b then HiddenTile.Ivy.Fifo.table (Shape.table P) k else []

theorem first (P w : Word) : queue P w 0=Weave.input w := rfl

theorem step {P w : Word} {k : Nat} {b : Bool} {u : Word} (h : queue P w k=b::u) :
    queue P w (k+1)=u++put P k b := by
  rw [queue,tick,←queue,h,takeOne,put]
  cases b <;> simp

theorem guarded (P w : Word) (k : Nat) : Guard (queue P w k) := by
  induction k with
  | zero => exact entered w
  | succ k ih =>
    rw [queue,tick,←queue]
    cases e : queue P w k with
    | nil => exact True.intro
    | cons b u =>
      rw [e,Guard] at ih
      rw [takeOne]
      split
      · exact ih.2.join (rule P k)
      exact ih.2

theorem Guard.short {v : Word} (h : Guard v) (g : v.length≤4) : tip v=false := by
  cases v with
  | nil => rfl
  | cons b u =>
    cases b
    · rfl
    have a := h.1 rfl
    rw [List.length_cons] at g
    omega

theorem speed (P w : Word) (k : Nat) : (queue P w k).length≤(queue P w (k+1)).length+1 := by
  rw [queue,queue,tick]
  cases line _ _ _ with
  | nil => simp
  | cons b v =>
    rw [takeOne]
    split <;> simp

theorem pace (P w : Word) (k j : Nat) :
    (queue P w k).length≤(queue P w (k+j)).length+j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have h := speed P w (k+j)
    rw [show k+(j+1)=k+j+1 by omega]
    omega

theorem countdown {P w : Word} {k : Nat} (h : (queue P w k).length≤4) (j : Nat) :
    (queue P w (k+j)).length=(queue P w k).length-j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := (guarded P w (k+j)).short (by omega)
    rw [Nat.add_succ,queue,tick,←queue]
    cases g : queue P w (k+j) with
    | nil =>
      rw [g,List.length_nil] at ih
      rw [takeOne,List.length_nil]
      omega
    | cons b v =>
      rw [g,List.length_cons] at ih
      rw [g] at e
      change b=false at e
      rw [takeOne,if_neg (by simp [e])]
      omega

theorem closes (P w : Word) (k : Nat) :
    (queue P w k).length≤4 ↔ queue P w (k+4)=[] := by
  rw [←List.length_eq_zero_iff]
  exact ⟨fun h => by rw [countdown h];omega,fun h => by have := pace P w k 4;omega⟩

def Valid (P w : Word) (k : Nat) := ∀j,j<k → queue P w j≠[]
def Last (P w : Word) (k : Nat) := Valid P w k ∧ queue P w k=[]

theorem valid (P w : Word) (k : Nat) : Valid P w (k+1) ↔ Valid P w k ∧ queue P w k≠[] := by
  refine ⟨fun h => ⟨fun j hj => h j (by omega),h k (by omega)⟩,?_⟩
  rintro ⟨h,g⟩ j hj
  rcases Nat.eq_or_lt_of_le (show j≤k by omega) with e|e
  · exact e.symm ▸ g
  exact h j e

theorem stops (P w : Word) :
    Halts CTS.next CTS.halted (CTS.initial (Shape.table P) (Weave.input w)) ↔ ∃k,Last P w k := by
  refine ⟨?_,fun ⟨k,h⟩ => ⟨k,h.2⟩⟩
  rintro ⟨k,e⟩
  change queue P w k=[] at e
  induction k with
  | zero => exact ⟨0,fun j hj => by omega,e⟩
  | succ k ih =>
    by_cases a : queue P w k=[]
    · exact ih a
    refine ⟨k+1,(valid ..).mpr ⟨?_,a⟩,e⟩
    intro j g t
    have b := countdown (P:=P) (w:=w) (k:=j) (by rw [t];decide) (k-j)
    rw [Nat.add_sub_of_le (by omega),t,List.length_nil,Nat.zero_sub] at b
    exact a (List.length_eq_zero_iff.mp b)

end Rule30.TrackBeacon
