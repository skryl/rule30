import Rule30.BobbinLogicReturnPressure

/-! Twenty-five histories of the nine-sweep divider. A horizontal
packet advances between consecutive histories. Exactly five of the
twenty-five transitions emit a packet for the next row. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Nine
open Drift (Sends)
open Action (act below)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

abbrev Site := Fin 25

def slot (i : Site) : Digit := ⟨i.val%5,Nat.mod_lt _ (by decide)⟩
def cursor (i : Site) : Digit := ⟨((i.val+2)/5)%5,Nat.mod_lt _ (by decide)⟩

def token (d : Digit) : Tape :=
  match d.val with
  | 0 | 1 => [1]
  | 2 => [2,3]
  | _ => [2]

def strip (d : Digit) : Nat → Tape
  | 0 => []
  | n+1 => token d ++ strip (d+1) n

def trace (i : Site) : Tape :=
  match i.val with
  | 0 => [0,4,1,1,0,0,1,2,3]
  | 1 => [0,4,1,1,1,0,1,2,3]
  | 2 => [0,4,1,1,2,0,1,2,3]
  | 3 => [1,4,1,2,2,0,1,2,3]
  | 4 => [1,4,1,2,2,0,2,2,0]
  | 5 => [1,4,1,2,2,0,3,4,0]
  | 6 => [1,0,1,2,2,0,3,4,0]
  | 7 => [1,1,1,2,2,0,3,4,0]
  | 8 => [2,1,1,2,3,0,3,4,0]
  | 9 => [2,2,1,2,3,0,3,4,0]
  | 10 => [2,3,1,2,3,0,3,4,0]
  | 11 => [2,3,1,3,3,0,3,0,1]
  | 12 => [2,3,1,4,3,1,3,0,1]
  | 13 => [3,4,1,4,3,1,3,0,1]
  | 14 => [3,4,1,0,3,1,3,0,1]
  | 15 => [3,4,1,1,3,1,4,0,1]
  | 16 => [3,4,1,2,3,2,0,0,1]
  | 17 => [3,4,1,3,3,3,1,0,1]
  | 18 => [4,4,1,4,3,4,1,0,1]
  | 19 => [4,4,1,0,4,4,1,1,1]
  | 20 => [4,4,1,1,0,0,1,1,2]
  | 21 => [4,4,1,2,0,0,1,1,2]
  | 22 => [4,4,1,3,0,0,1,1,2]
  | 23 => [0,4,1,4,0,0,1,2,3]
  | _ => [0,4,1,0,0,0,1,2,3]

def gain (i : Site) : Nat :=
  match i.val with
  | 10 | 13 | 14 | 15 | 18 => 1
  | _ => 0

def target (i : Site) : Digit :=
  match i.val with
  | 11 | 12 | 13 => 1
  | 14 => 2
  | 15 => 3
  | 16 | 17 | 18 => 4
  | _ => 0

theorem stamp (i : Site) :
    (trace i).length=9 ∧ cursor i::(trace i).tail=trace i := by decide +revert +kernel

theorem packet (i : Site) :
    Sends (trace i) (token (slot i)) (trace (i+1)) (strip (target i) (gain i)) := by
  apply Reel.sound
  decide +revert +kernel

theorem cycle (i : Site) : slot (i+1)=slot i+1 := by decide +revert +kernel

theorem sent (i : Site) :
    gain i=0 ∧ target (i+1)=target i ∨
    gain i=1 ∧ target (i+1)=target i+1 := by decide +revert +kernel

def reach (i : Site) : Nat → Site
  | 0 => i
  | n+1 => reach (i+1) n

def retained (i : Site) : Nat → Nat
  | 0 => 0
  | n+1 => gain i + retained (i+1) n

theorem row (i : Site) (n : Nat) :
    Sends (trace i) (strip (slot i) n) (trace (reach i n)) (strip (target i) (retained i n)) := by
  induction n generalizing i with
  | zero => exact Sends.empty _
  | succ n ih =>
    have u := (packet i).join (ih (i+1))
    rw [cycle] at u
    rw [strip,reach,retained]
    rcases sent i with ⟨e,r⟩|⟨e,r⟩
    · rw [e,r,strip,List.nil_append] at u
      rw [e,Nat.zero_add]
      exact u
    rw [e,r,strip,strip,List.append_nil] at u
    rw [e,Nat.add_comm]
    exact u

theorem plus (i : Site) (n m : Nat) :
    reach i (n+m)=reach (reach i n) m ∧
    retained i (n+m)=retained i n+retained (reach i n) m := by
  induction n generalizing i with
  | zero => simp [reach,retained]
  | succ n ih =>
    obtain ⟨h,k⟩ := ih (i+1)
    rw [Nat.succ_add,reach,h,reach,retained,k,retained,Nat.add_assoc]
    exact ⟨rfl,rfl⟩

theorem lap (i : Site) : reach i 25=i ∧ retained i 25=5 := by decide +revert +kernel

theorem divide (i : Site) (m r : Nat) :
    reach i (25*m+r)=reach i r ∧ retained i (25*m+r)=5*m+retained i r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ,show 25*m+25+r=25+(25*m+r) by omega]
    obtain ⟨a,b⟩ := plus i 25 (25*m+r)
    rw [(lap i).1] at a b
    rw [(lap i).2] at b
    rw [a,b,ih.1,ih.2]
    exact ⟨rfl,by omega⟩

def loaded (i : Site) (n : Nat) (c : Tape) : State :=
  ⟨cursor i,strip (slot i) n ++ c⟩

def link (c : Tape) (i j k : Site) :=
  slot k=target i ∧ act c (trace j)=(trace i).tail++[cursor k]

/-- The controller has to bridge a one-sweep shift. The next controller
is exactly the surviving word, with no external phase assignment. -/
theorem run {i j k : Site} {c : Tape} (h : link c i j k) {n : Nat} (u : reach i n=j) :
    turns (loaded i n c) 9 = loaded k (retained i n) (below c (trace j)) := by
  subst j
  have v := (row i n).join (show Sends (trace (reach i n)) c
    ((trace i).tail++[cursor k]) (below c (trace (reach i n))) from ⟨h.2,rfl⟩)
  have r := Scale.closes (p:=cursor i) (q:=cursor k) (i:=trace i)
    (a:=strip (slot i) n++c) (by rw [v.1,←List.cons_append,(stamp i).2])
  rw [v.2,(stamp i).1,←h.1] at r
  exact r

theorem family {i k : Site} {c : Tape} {r : Nat} (h : link c i (reach i r) k) (m : Nat) :
    turns (loaded i (25*m+r) c) 9 =
      loaded k (5*m+retained i r) (below c (trace (reach i r))) := by
  have z := run h (divide i m r).1
  rw [(divide i m r).2] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Nine
