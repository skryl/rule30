import Rule30.CompassQueueFlareSpoolCode

/-! Ordinary cyclic tag rules (00,01) with arbitrary independent 10 and 01 pairs. The first full pass writes a complete vector of generated pairs. The next pass compacts them to one live pair per high bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

abbrev Word := Spool.Word
abbrev Cfg := Spool.Cfg
abbrev low := Spool.low
abbrev high := Spool.high
abbrev program := Spool.program

def input (v : Word) := v.flatMap fun b => [!b,b]
def written (v : Word) := v.flatMap fun b => [false,b]
def live : Nat → Word
  | 0 => []
  | n+1 => false::true::live n
def emitted (v : Word) := live (v.count true)

def lead (v : Word) (i : Nat) := input (v.drop i) ++ written (v.take i)
def pass (v : Word) (i : Nat) := written (v.drop i) ++ emitted (v.take i)
def tape (v : Word) (p : Nat) :=
  if p<v.length then lead v p else pass v (p-v.length)

def second (v : Word) (p : Nat) :=
  if p<v.length && !(v[p]?.getD false) then (tape v p).tail ++ [false,false]
  else (tape v p).tail
def view (v : Word) (j : Nat) :=
  if j%2=0 then low (tape v (j/2)) else high (second v (j/2))
def source (v : Word) (j : Nat) := iterateSource CTS.next (CTS.initial program (input v)) j

variable {v : Word} {i p j : Nat}

theorem end_pair (n : Nat) : live n ++ [false,true]=live (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [live,List.cons_append,List.cons_append,ih];rfl

theorem update (v : Word) (b : Bool) :
    emitted (v ++ [b])=emitted v ++ (if b then [false,true] else []) := by
  rw [emitted,emitted,List.count_append]
  cases b
  · simp
  simp [end_pair]

theorem front (l : i<v.length) :
    lead v i=(!v[i])::v[i]::(input (v.drop (i+1)) ++ written (v.take i)) ∧
    lead v (i+1)=input (v.drop (i+1)) ++ written (v.take i) ++ [false,v[i]] := by
  constructor
  · rw [lead,List.drop_eq_getElem_cons l]
    rfl
  rw [lead,List.take_succ_eq_append_getElem l,written,List.flatMap_append,
    List.append_assoc]
  simp only [written,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem back (l : i<v.length) :
    pass v i=false::v[i]::(written (v.drop (i+1)) ++ emitted (v.take i)) ∧
    pass v (i+1)=written (v.drop (i+1)) ++ emitted (v.take i) ++
      (if v[i] then [false,true] else []) := by
  constructor
  · rw [pass,List.drop_eq_getElem_cons l]
    rfl
  rw [pass,List.take_succ_eq_append_getElem l,update,List.append_assoc]

theorem complete (v : Word) : lead v v.length=written v ∧ pass v 0=written v := by
  simp [lead,pass,input,written,emitted,live]

theorem leading (l : p≤v.length) : tape v p=lead v p := by
  rw [tape]
  split
  · rfl
  rw [show p=v.length by omega,Nat.sub_self,(complete v).1,(complete v).2]

theorem later (v : Word) (p : Nat) : tape v (v.length+p)=pass v p := by
  rw [tape,if_neg (by omega),Nat.add_sub_cancel_left]

theorem final (l : 2*v.length≤p) : tape v p=live (v.count true) := by
  rw [tape,if_neg (by omega),pass,List.drop_eq_nil_of_le (by omega),
    List.take_of_length_le (by omega)]
  rfl

theorem intervening (l : p<v.length) :
    Spool.Next (low (tape v p)) (high (second v p)) ∧
    Spool.Next (high (second v p)) (low (tape v (p+1))) := by
  rw [second,List.getElem?_eq_getElem l,leading (Nat.le_of_lt l),leading l,
    (front l).1,(front l).2]
  cases h : v[p]
  · simp only [l,decide_true,List.tail_cons,Option.getD_some,Bool.not_false,
      Bool.and_self,if_true]
    exact ⟨first_step _,second_zero _⟩
  simp only [l,decide_true,List.tail_cons,Option.getD_some,Bool.not_true,
    Bool.and_false,Bool.false_eq_true,if_false]
  exact ⟨first_zero _,second_step _⟩

theorem returning (l : i<v.length) :
    let p := v.length+i
    Spool.Next (low (tape v p)) (high (second v p)) ∧
    Spool.Next (high (second v p)) (low (tape v (p+1))) := by
  dsimp only
  rw [second,if_neg (by simp [show ¬v.length+i<v.length by omega]),later,Nat.add_assoc,later,(back l).1,(back l).2]
  cases h : v[i]
  · rw [if_neg (by decide),List.append_nil]
    exact ⟨first_zero _,second_zero _⟩
  exact ⟨first_zero _,second_step _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel
