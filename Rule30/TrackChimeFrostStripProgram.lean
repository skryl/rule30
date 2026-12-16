import Rule30.TrackChimeFrostStripRun

/-! A finite list in physical order, beginning at the rightmost block.
The number of blocks is linear in the unpadded input length. -/
namespace Rule30.TrackChime.Frost.Strip
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

def extra := origin p (tape p w)-height p w

def ops :=
  batch 0 (chunks (height p w)) ++ batch 1 (chunks (extra p w)) ++
  batch 2 (chunks (pad p w)) ++ w.map digit

theorem levels : extra p w+height p w=origin p (tape p w) := by
  have g := floor p w
  have f := Nat.lt_two_pow_self (n:=height p w)
  rw [←size] at f
  unfold extra
  omega

theorem fits : (ops p w).length≤blocks p w := by
  have a := (budgeted p w).1
  have b := (ranges p w).2
  have c := levels p w
  have d := Pin.width p w
  rw [width] at c
  unfold budget at a
  unfold span at b
  simp only [ops,batch,chunks,List.length_append,List.length_map,List.length_cons,
    List.length_replicate]
  omega

def source (n : Nat) := decide (span p w≤n)
def initial : Streams := (source p w,source p w)

theorem train : Train (source p w) (span p w) 1 := by
  refine ⟨by decide,fun t => ?_⟩
  simp only [source,decide_eq_true_eq,Nat.mul_one]
  exact ⟨fun l => ⟨t-span p w,by omega⟩,by rintro ⟨_,e⟩;omega⟩

def clock (k : Nat) := Snap.skip (Divider.assemble (List.replicate k .halve))

theorem clocks :
    (ops p w).foldl shift (initial p w)=
      (clock (origin p (tape p w)),Snap.feed p (tape p w)) := by
  obtain ⟨f,a,b⟩ := first (chunks (height p w)) (train p w)
  rw [total,Nat.mul_one,←size] at b
  obtain ⟨g,c,d⟩ := last (chunks (extra p w)) b
  rw [total,size,←Nat.pow_add,levels] at d
  have e := equal d (Snap.once (Divider.every _))
  rw [ops,initial,List.foldl_append,List.foldl_append,List.foldl_append,a,c,zeros _ g d,
    total,digits,e]
  simp only [Snap.feed,Snap.assemble,Divider.parts,List.foldl_append,List.foldl_cons,
    List.foldl_nil,Snap.input,Snap.binary,Snap.part,clock,Divider.assemble,tape,serial]

theorem starts (k n : Nat) (h : 0<n) : clock k n=decide (2^k ∣ n) := by
  apply Bool.eq_iff_iff.mpr
  rw [clock,(Snap.once (Divider.every k)).2,decide_eq_true_eq]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j+1,by rw [Nat.mul_succ,Nat.mul_comm (2^k) j,Nat.add_comm]⟩
  rintro ⟨j,rfl⟩
  cases j with
  | zero => simp at h
  | succ j => exact ⟨j,by rw [Nat.mul_succ,Nat.mul_comm (2^k) j,Nat.add_comm]⟩

theorem opened (n : Nat) (h : 0<n) :
    atTick ((ops p w).foldl shift (initial p w)) n=Grid.input p (tape p w) (origin p (tape p w)) n := by
  simp only [clocks,atTick,Grid.input,starts _ _ h,Slate.begins,Slate.start]
  rw [Slate.partway,List.take_of_length_le (Divider.capacity _ _)]
  rfl

theorem begin (v : Word) : boot p v 0=Slate.inject p true false := by
  have h := (Snap.seeded p v).earlier (k:=0)
  have a : 0<Snap.date p v 0 := by
    rw [Snap.date,Snap.beginTime,Sieve.scale]
    exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  unfold Snap.feed at h
  rw [boot,Slate.begins,Slate.start,decide_eq_true (Nat.dvd_zero _),
    Slate.partway,List.take_of_length_le (Divider.capacity _ _),Bool.eq_false_iff.mpr (h a)]

end Rule30.TrackChime.Frost.Strip
