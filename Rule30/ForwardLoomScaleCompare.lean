import Rule30.ForwardLoomScaleBoard

/-! The moving pin chooses which letter the stationary alarm
compares in two independent input words. -/
namespace Rule30.ForwardLoom.Scale
open Weave

def compare (u v : List Bool) : Script := u.map some++none::v.map some
def source (j : Int) (s : Bool) : Row := fun i => if i=j then s else false
def install (u v : List Bool) (s : Bool) :=
  board (source (pin (compare u v)) s) (compare u v) v.length

theorem total (u : List Bool) (w : Script) (s : Bool) :
    score (u.map some++w) s=u.count s+score w s := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.map_cons,List.cons_append,score,update,ih,List.count_cons,points]
    cases b <;> cases s <;> simp <;> omega

theorem score_compare (u v : List Bool) (s : Bool) :
    score (compare u v) s=u.count s+v.count (!s) := by
  have z := total v [] (!s)
  rw [List.append_nil,score,Nat.add_zero] at z
  rw [compare,total,score,points,update,Nat.zero_add,z]

theorem counts (u : List Bool) (s : Bool) :
    u.count s+u.count (!s)=u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.count_cons,List.count_cons,List.length_cons]
    cases a <;> cases s <;> simp at * <;> omega

theorem test (u v : List Bool) (s : Bool) :
    score (compare u v) s<v.length ↔ u.count s<v.count s := by
  rw [score_compare,←counts v s]
  omega

theorem correct (u v : List Bool) (s : Bool) :
    detector.eventually (install u v s) ↔ u.count s<v.count s := by
  rw [install,exact,source,if_pos rfl,test]

theorem singleton (u v : List Bool) (i : Int) :
    install u v false i≠install u v true i ↔ i=pin (compare u v) := by
  by_cases h : i<pin (compare u v)
  · rw [install,install,separate _ (source (pin (compare u v)) true) _ _ h]
    simp [Int.ne_of_lt h]
  rw [install,install,above _ _ _ (by omega),above _ _ _ (by omega),source,source]
  by_cases e : i=pin (compare u v) <;> simp [e]

theorem direction (u v : List Bool) (n : u.length=v.length) :
    (detector.eventually (install u v true) ↔ u.count true<v.count true) ∧
    (detector.eventually (install u v false) ↔ v.count true<u.count true) := by
  have a := counts u true
  have b := counts v true
  simp only [Bool.not_true] at a b
  rw [correct,correct]
  exact ⟨Iff.rfl,by omega⟩

end Rule30.ForwardLoom.Scale
