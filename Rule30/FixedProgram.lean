import Rule30.Latched
import Rule30.StationaryProgram

namespace Rule30.Latched
open Stationary

private theorem skew_start (t : Nat) : col 440 t=col 296 (t+1) ∧
    read (state 440).2 t=read (state 296).2 (t+1) := by
  have p : ∀ j : Fin 17, col 440 j.val=col 296 (j.val+1) ∧
      read (state 440).2 j.val=read (state 296).2 (j.val+1) := by
    decide +kernel
  have q := p ⟨t%17,by omega⟩
  simp only [col,read,Nat.mod_mod,show (t%17+1)%17=(t+1)%17 by omega] at q
  exact q

private theorem skew (n t : Nat) (h : 296 ≤ n) : col (n+144) t=col n (t+1) ∧
    read (state (n+144)).2 t=read (state n).2 (t+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j generalizing t with
  | zero => exact skew_start _
  | succ j ih =>
    rw [←Nat.add_assoc,Nat.succ_add]
    refine ⟨?_,(ih t).1⟩
    rw [backward (296+j+144),backward (296+j),(ih (t+1)).1,(ih t).1,(ih t).2]

private def push (c : Bool) (p : Bool×Bool) := (localRule c p.1 p.2,p.1)

def pairs (y : Nat → Bool) (p : Bool×Bool) : Nat → Bool×Bool
  | 0 => p
  | n+1 => push (y n) (pairs y p n)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem sync : ∀ p : Bool×Bool,
    pairs (fun j => col (296+j) 0) p 144 = (col 296 0,read (state 296).2 0) := by
  rintro ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem track (y : Nat → Bool) (p : Bool×Bool) (a : Nat)
    (eq : ∀ j, y (a+j) = col (296+j) 0) (j : Nat) :
    pairs y p (a+144+j) =
      (col (296+j) 0, read (state (296+j)).2 0) := by
  induction j with
  | zero =>
    have aux (m : Nat) : pairs y p (a+m) =
        pairs (fun j => col (296+j) 0) (pairs y p a) m := by
      induction m with
      | zero => rfl
      | succ m ih => rw [← Nat.add_assoc,pairs,pairs,eq,ih]
    rw [Nat.add_zero,Nat.add_zero,aux,sync]
  | succ j ih =>
    rw [←Nat.add_assoc,pairs,ih,show a+144+j=a+(j+144) by omega,eq,
      ←Nat.add_assoc,(skew (296+j) 0 (by omega)).1,←Nat.add_assoc,backward]
    rfl

def tape : List Bool → Nat → Bool
  | [], n => col n 0
  | c::cs, n => (pairs (tape cs) (c,false) n).1

def span (cs : List Bool) := 296+144*cs.length

theorem background (cs : List Bool) (j : Nat) :
    tape cs (span cs+j) = col (296+j) 0 := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih =>
    rw [show span (c::cs)=span cs+144 by simp [span];omega,tape,
      track _ _ _ ih]

def Program (x : Row) (cs : List Bool) :=
  ∀ n : Nat, x (-(n : Int)) = tape cs n

variable {x : Row} {c b : Bool} {cs : List Bool}

theorem Program.head (h : Program x (c::cs)) : x 0 = c := h 0

theorem Program.advance (h : Program x (c::cs)) (s : Masked x) :
    Program (step x) cs := by
  intro n
  rw [step,show -(n:Int)-1= -((n+1:Nat):Int) by omega,h,h,tape,tape,pairs]
  have u : ((pairs (tape cs) (c,false) n).1 || x (-(n:Int)+1)) =
      ((pairs (tape cs) (c,false) n).1 || (pairs (tape cs) (c,false) n).2) := by
    cases n with
    | zero =>
      cases c with
      | false =>
        change (false || x 1) = _
        rw [s h.head]
        rfl
      | true => rfl
    | succ n =>
      rw [show -((n+1:Nat):Int)+1= -(n:Int) by omega,h]
      rfl
  simp only [push,localRule,u,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

def cached (n : Nat) (f : Nat → Bool) : Nat → Bool :=
  let a := Array.ofFn fun i : Fin n => f i.val
  fun j => if h : j<a.size then a[j] else f j

theorem cached_eq (n : Nat) (f : Nat → Bool) : cached n f = f := by
  funext j
  simp [cached]

def tabulate (width : Nat) : List Bool → Nat → Bool
  | [] => cached width (fun n => col n 0)
  | c::cs =>
    let y := tabulate width cs
    cached width (fun n => (pairs y (c,false) n).1)

theorem tabulate_eq (width : Nat) (cs : List Bool) :
    tabulate width cs = tape cs := by
  induction cs with
  | nil => rw [tabulate,cached_eq];rfl
  | cons c cs ih => rw [tabulate,cached_eq,ih];rfl

private def rowData (cs : List Bool) (b : Bool) : List Bool :=
  let m := span cs
  let q := tabulate m cs
  List.ofFn fun j : Fin (m+13) =>
    if j.val < m then q (m-1-j.val) else Stationary.seed b ((j.val : Int)+1-m)

def loaded (f : List Bool → List Bool) : Encoding where
  left := encode.left
  right := encode.right
  start w := 1-(span (f w.tail) : Int)
  data w := rowData (f w.tail) (w.head?.getD false)

theorem left_at (j : Nat) : encode.left.read j = col (296+j) 0 := by
  have eq := encoded [] (-296-j) (by omega)
  rw [Encoding.row,show encode.start [] = -295 by rfl, if_pos (by omega),
    seed,if_pos (by omega),show (-295-(-296-(j:Int))-1).toNat=j by omega,
    show (-(-296-(j:Int))).toNat=296+j by omega] at eq
  exact eq

theorem scheduled (f : List Bool → List Bool) (w : List Bool) :
    Program ((loaded f).row w) (f w.tail) := by
  intro n
  simp only [Encoding.row,loaded]
  split
  · rename_i h
    rw [left_at,show (1 - (span (f w.tail) : Int) - -(n:Int) - 1).toNat =
        n-span (f w.tail) by omega, ←background,Nat.add_sub_of_le (by omega)]
  rename_i h
  simp only [rowData,List.length_ofFn,tabulate_eq]
  rw [dif_pos (by omega)]
  simp only [List.get_eq_getElem,List.getElem_ofFn,if_pos (by omega :
    (-(n:Int) - (1 - (span (f w.tail) : Int))).toNat < span (f w.tail))]
  rw [tabulate_eq]
  congr 1
  omega

theorem stored (f : List Bool → List Bool) (w : List Bool) :
    Stationary.Ready ((loaded f).row w) (w.head?.getD false) := by
  refine (Stationary.initial _).change ?_
  intro i lo hi
  simp only [Encoding.row,loaded,rowData,List.length_ofFn]
  rw [if_neg (by omega),dif_pos (by omega)]
  simp only [List.get_eq_getElem,List.getElem_ofFn,if_neg (by omega :
    ¬(i - (1 - (span (f w.tail) : Int))).toNat < span (f w.tail))]
  congr 1
  omega

end Rule30.Latched
