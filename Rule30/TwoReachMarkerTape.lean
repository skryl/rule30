import Rule30.TwoReachMarkerDecode

/-!
A sequence of comparisons with arbitrary independent input widths.
The width of each job fixes its command budget. No earlier decision
is used by the command generator. Each operand appears once.
-/
namespace Rule30.Two.Reach.Marker.Series
open Feedback.Five (State eval compose packet)
open Feedback.Five.Serial (Input words)
open First

structure Job where
  width : Nat
  x : Nat
  y : Nat
  left : x<width
  right : y<width

def cross := [true,false,false,false,false]
def bracket := cross++[false,true]

theorem reset (v : Bool) : eval cross (pack true v)=pack v true := by cases v <;> rfl

theorem pass (v : Bool) : eval bracket (pack true v)=pack true v := by
  rw [bracket,compose,reset,header]

def Job.code (j : Job) := moves j.x j.y j.width++bracket
def Job.act (j : Job) (v : Bool) := verdict v j.x j.y
abbrev Tape := Nat → Job

def head (f : Tape) : Nat → List Bool
  | 0 => [false,true]
  | j+1 => head f j++(f j).code

def boundary (f : Tape) : Nat → Nat
  | 0 => 2
  | j+1 => boundary f j+duration (f j).width+7

def mode (f : Tape) (v : Bool) : Nat → Bool
  | 0 => v
  | j+1 => (f j).act (mode f v j)

def input (f : Tape) : Input := fun i => (head f i)[i]?.getD false

theorem length (f : Tape) (j : Nat) : (head f j).length=boundary f j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [head,List.length_append,ih,Job.code,List.length_append,moves,
      Dense.words_length,boundary,Nat.add_assoc];rfl

theorem grows (f : Tape) (j : Nat) : j<boundary f j := by
  induction j with
  | zero => rw [boundary];decide
  | succ j ih => rw [boundary,duration];omega

theorem longer (f : Tape) {k j : Nat} (l : k≤j) : ∃ u, head f j=head f k++u := by
  induction j with
  | zero => rw [show k=0 by omega];exact ⟨[],by simp⟩
  | succ j ih =>
    by_cases e : k=j+1
    · rw [e];exact ⟨[],by simp⟩
    obtain ⟨u,h⟩ := ih (by omega)
    exact ⟨u++(f j).code,by rw [head,h,List.append_assoc]⟩

theorem within (f : Tape) {i j : Nat} (h : i<boundary f j) :
    input f i=(head f j)[i]?.getD false := by
  unfold input
  rcases Nat.le_total i j with l|l
  · obtain ⟨u,z⟩ := longer f l
    rw [z,List.getElem?_append_left (by rw [length];exact grows f i)]
  obtain ⟨u,z⟩ := longer f l
  rw [z,List.getElem?_append_left (by rw [length];exact h)]

theorem exact_head (f : Tape) (j : Nat) : words (input f) (boundary f j)=head f j := by
  unfold words
  apply List.ext_getElem (by rw [List.length_map,List.length_range,length])
  intro i h g
  rw [List.length_map,List.length_range] at h
  rw [List.getElem_map,List.getElem_range,within f h,List.getElem?_eq_getElem g]
  rfl

theorem pin (f : Tape) (j k : Nat) (h : k<duration (f j).width) :
    input f (boundary f j+k)=feed false (f j).x (f j).y k := by
  have d : boundary f j+k<boundary f (j+1) := by rw [boundary];omega
  rw [within f d,head,List.getElem?_append_right (by rw [length];omega),length,
    Nat.add_sub_cancel_left,Job.code,List.getElem?_append_left (by rw [moves,Dense.words_length];exact h),
    moves,words,List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range];exact h),List.getElem_range]
  rfl

theorem chunk (f : Tape) (j n : Nat) (h : n≤(f j).width) :
    words (input f) (boundary f j+duration n)=
      head f j++moves (f j).x (f j).y n := by
  rw [Dense.words_join,exact_head]
  apply congrArg (head f j++·)
  apply List.map_congr_left
  intro k u
  have a := List.mem_range.mp u
  exact pin f j k (by unfold duration at *;omega)

theorem handoff (f : Tape) (v : Bool) (j : Nat) :
    eval (head f j) (pack v true)=pack true (mode f v j) := by
  induction j with
  | zero => exact header v
  | succ j ih =>
    rw [head,compose,ih,Job.code,compose,compare (f j).left (f j).right,pass]
    rfl

theorem phase (f : Tape) (v : Bool) (j n : Nat) (h : n≤(f j).width) :
    eval (words (input f) (boundary f j+duration n)) (pack v true)=
      level (mode f v j) (f j).x (f j).y n := by
  rw [chunk f j n h,compose,handoff,counter]

end Rule30.Two.Reach.Marker.Series
