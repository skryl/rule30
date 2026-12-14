import Rule30.PacketFactor

/-!
A finite-word recurrence for the consumed prefix. Its domain is
recognized by two copies of the original four-symbol transducer.
Every finite word can be brought into the domain by adjoining two
digits. Its successor uses only the current prefix, marker and command.
-/
namespace Rule30.Diagonal.Packets
open GrowingWord (append write last scan two three)
open Sections (drop)
open Forward (Op act)

def Guarded (p : List Digit) : Prop :=
  0 < p.length ∧ last zero p = zero ∧ (last zero (write zero p)).1 = true

theorem final_carry (q : Digit) (p : List Digit) (t : Tape) (pos : 0<p.length) :
    scan q (append p t) (p.length-1) = last q p := by
  induction p generalizing q with
  | nil => simp at pos
  | cons a p ih =>
    rw [GrowingWord.append,GrowingWord.scan_put,GrowingWord.last]
    cases p with
    | nil => rfl
    | cons b p =>
      rw [List.length_cons,List.length_cons,Nat.add_sub_cancel,GrowingWord.put]
      exact ih _ (by simp)

theorem guarded (p : List Digit) (t : Tape) :
    Guarded p ↔ Active (append p t) p.length := by
  by_cases pos : 0<p.length
  · have f : turn (append p t) (p.length-1) = last zero p := by
      rw [GrowingWord.start,final_carry _ _ _ pos]
    have g : turn (turn (append p t)) (p.length-1) = last zero (write zero p) := by
      rw [GrowingWord.start,GrowingWord.start, GrowingWord.split,
          ← GrowingWord.length_write zero p,final_carry _ _ _ (by
            rw [GrowingWord.length_write];exact pos)]
    exact ⟨fun ⟨_,h,i⟩ => ⟨pos,f.trans h,by rw [g,i]⟩,
      fun a => ⟨pos,f.symm.trans a.first,by rw [← g,a.second]⟩⟩
  · exact ⟨fun a => False.elim (pos a.1),fun a => False.elim (pos a.pos)⟩

theorem concat_write (q : Digit) (p r : List Digit) :
    write q (p++r) = write q p ++ write (last q p) r := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih => rw [List.cons_append,write,ih,write,last,List.cons_append]

/-- A two-digit adapter for any incoming prefix. -/
def cap (p : List Digit) : List Digit :=
  let middle := takeBack three (last zero (write zero p))
  [takeBack middle (last zero p),takeBack zero middle]

theorem adapter (p : List Digit) : Guarded (p++cap p) := by
  have inv (x q : Digit) : send (takeBack x q) q = x := by
    simp [takeBack,send,localRule,Bool.xor_assoc]
  refine ⟨by simp [cap],?_,?_⟩
  · rw [GrowingWord.last_join]
    simp only [cap,last,inv]
  · rw [concat_write,GrowingWord.last_join]
    simp only [cap,write,last,inv]
    rfl

def block (x : Bool) (c : Op) : List Digit :=
  List.ofFn fun j : Fin 228 =>
    if j.val=0 then (true,x) else letter c j.val

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem block_size (x : Bool) (c : Op) : (block x c).length = 228 := by
  simp only [block,List.length_ofFn]

theorem block_head (x : Bool) (w : Stream) :
    marked x w = append (block x (w 0)) (stream (shift w 1)) := by
  funext i
  by_cases lt : i < 228
  · rw [GrowingWord.inside _ _ _ (by rw [block_size];exact lt)]
    simp only [block,List.getElem_ofFn,marked,stream,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
  rw [marked,if_neg (by omega),concat,
      show i=228+(i-228) by omega]
  have a := GrowingWord.beyond (command (w 0)) (stream (shift w 1)) (i-228)
  have b := GrowingWord.beyond (block x (w 0)) (stream (shift w 1)) (i-228)
  rw [length] at a
  rw [block_size] at b
  exact a.trans b.symm

def passes (p : List Digit) : Nat → List Digit
  | 0 => p
  | k+1 => write zero (passes p k)

theorem pass_size (p : List Digit) (k : Nat) : (passes p k).length = p.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [passes,GrowingWord.length_write,ih]

theorem split_passes (p : List Digit) (t : Tape) (k : Nat) :
    ∃ v, powers (append p t) k = append (passes p k) v := by
  induction k with
  | zero => exact ⟨t,rfl⟩
  | succ k ih =>
    obtain ⟨v,e⟩ := ih
    rw [powers,e,GrowingWord.start,GrowingWord.split,passes]
    exact ⟨_,rfl⟩

def rewrite (p : List Digit) (x : Bool) (c : Op) := passes (p++block x c) 84

theorem growth (p : List Digit) (x : Bool) (c : Op) :
    (rewrite p x c).length = p.length + 228 := by
  rw [rewrite,pass_size,List.length_append,block_size]

theorem launch {p : List Digit} (a : Guarded p) (x : Bool) (w : Stream) :
    Frame (append p (marked x w)) p.length x w :=
  ⟨(guarded _ _).mp a,funext (GrowingWord.beyond _ _)⟩

theorem finite {p : List Digit} (a : Guarded p) (x : Bool) (w : Stream) :
    Guarded (rewrite p x (w 0)) ∧
    powers (append p (marked x w)) 84 =
      append (rewrite p x (w 0)) (marked (act (w 0) x) (shift w 1)) := by
  let r := rewrite p x (w 0)
  obtain ⟨t,e⟩ := split_passes (p++block x (w 0)) (stream (shift w 1)) 84
  rw [GrowingWord.append_join,← block_head] at e
  have m := (launch a x w).next
  rw [← growth p x (w 0),e] at m
  have b : t = marked (act (w 0) x) (shift w 1) := by
    funext i
    exact (GrowingWord.beyond r t i).symm.trans (congrFun m.data i)
  exact ⟨(guarded _ t).mpr m.active,e.trans (congrArg (append r) b)⟩

end Rule30.Diagonal.Packets
