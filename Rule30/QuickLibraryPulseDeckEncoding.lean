import Rule30.QuickLibraryPulseDeckCap
import Rule30.QuickLibraryPulseDeckData
import Rule30.WatchedEncoding

/-!
Encoding a program and a payload between fixed periodic tails.
A unary header locates the origin inside the finite patch.
It is decoded by the encoding function, outside the evolving row.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Deck
open Watched (pack pack_bit)
open Watched.Control (Rail)

def stock (b : Bool) := List.ofFn (fun i : Fin 13 => (tag b).testBit i.val)
def initial (b : Bool) (u : List Bool) := load b (pack (u++[true]))
def record (b : Bool) (u : List Bool) := stock b ++ (u++[true])

theorem pack_record (b : Bool) (u : List Bool) : pack (record b u)=initial b u := by
  apply Nat.eq_of_testBit_eq
  intro i
  have len : (stock b).length=13 := List.length_ofFn
  rw [pack_bit,record,initial]
  by_cases low : i<13
  · rw [load_low b _ low,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
    simp only [stock,List.getElem_ofFn,Option.getD_some]
  obtain ⟨j,rfl⟩ : ∃ j, i=13+j := ⟨i-13,by omega⟩
  rw [load_high,pack_bit,List.getElem?_append_right (by omega),len,show 13+j-13=j by omega]

theorem top (b : Bool) (u : List Bool) : Watched.Top (initial b u) (13+u.length) := by
  constructor
  · rw [initial,load_high]
    exact (Watched.terminated u).1
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j, i=13+j := ⟨i-13,by omega⟩
  rw [initial,load_high]
  exact (Watched.terminated u).2 _ (by omega)

def header : List Bool → Nat × List Bool
  | [] => (0,[])
  | false::u => (0,u)
  | true::u => let p := header u; (p.1+1,p.2)

def frame (left : Period) : Encoding where
  left := left
  right := ⟨[false],by decide⟩
  start u := -↑(header u).1
  data u := (header u).2

def patch (p : Rail) (m : Nat) :=
  List.ofFn (fun i : Fin m => p (m-1-i.val))

def box (p : Rail) (m : Nat) (v : List Bool) :=
  List.replicate m true ++ false::(patch p m ++ v)

private theorem parse (m : Nat) (v : List Bool) :
    header (List.replicate m true ++ false::v)=(m,v) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,List.cons_append,header,ih]

private def place (p : Period) (z : Nat × List Bool) (i : Int) :=
  if i < -↑z.1 then p.read (-↑z.1-i-1).toNat
  else if h : (i- -↑z.1).toNat < z.2.length then z.2.get ⟨(i- -↑z.1).toNat,h⟩
  else (⟨[false],by decide⟩ : Period).read ((i- -↑z.1).toNat-z.2.length)

theorem boxed (p : Rail) (m : Nat) (left : Period)
    (tail : ∀ j, left.read j=p (j+m)) (v : List Bool) :
    (frame left).row (box p m v)=seed p (pack v) := by
  funext i
  change place left (header (box p m v)) i=_
  rw [box,parse,place,seed]
  dsimp only
  by_cases lt : i< -(m:Int)
  · rw [if_pos lt,if_pos (by omega),tail,show (-↑m-i-1).toNat+m=(-1-i).toNat by omega]
  rw [if_neg lt]
  have len : (patch p m).length=m := List.length_ofFn
  by_cases neg : i<0
  · have hk : (i- -↑m).toNat<(patch p m).length := by omega
    rw [if_pos neg,dif_pos (by rw [List.length_append];omega),List.get_eq_getElem,
      List.getElem_append_left hk]
    simp only [patch,List.getElem_ofFn,show m-1-(i- -↑m).toNat=(-1-i).toNat by omega]
  rw [if_neg neg,pack_bit]
  by_cases small : i.toNat<v.length
  · rw [dif_pos (by rw [List.length_append];omega),List.get_eq_getElem,
      List.getElem_append_right (show (patch p m).length≤(i- -↑m).toNat by omega),
      List.getElem?_eq_getElem small]
    simp only [Option.getD_some]
    congr 1
    omega
  rw [dif_neg (by rw [List.length_append];omega),List.getElem?_eq_none (by omega)]
  simp [Period.read]

namespace Cap

def wall : Period := ⟨[true,false],by decide⟩
def machine := frame wall

def encode (s : Script) (n : Nat) (b : Bool) (u : List Bool) :=
  box (rail s 0 n) (624*n) (record b u)

theorem encoded (s : Script) (n : Nat) (b : Bool) (u : List Bool) :
    machine.row (encode s n b u)=start s n (initial b u) := by
  have tail (j : Nat) : wall.read j=rail s 0 n (j+624*n) := by
    rw [fixed]
    change [true,false][j%2]'(by simp;omega)=decide (j%2=0)
    by_cases e : j%2=0
    · simp [e]
    simp [e,show j%2=1 by omega]
  rw [machine,encode,boxed _ _ _ tail,pack_record]
  rfl

theorem complete (s : Script) (n : Nat) (b : Bool) (u : List Bool) :
    let w := initial b u
    let row := machine.row (encode s n b u)
    (∀ k≤n, run row (104*k)=seed (rail s k (n-k)) (word s w k) ∧
      Watched.Top (word s w k) (13+u.length+104*k)) ∧
    (∀ t, alarm.fires (run row t) ↔
      t/104<n ∧ t%104=0 ∧ s (t/104)=.probe ∧ control s w (t/104)=true) := by
  have h : Reg b (initial b u) := loaded _ _
  rw [encoded]
  exact ⟨fun k le => ⟨orbit s h le,grows s (top b u) k⟩,exact_time s h n⟩

end Cap

end Rule30.Quick.Seven.Library.Pulse.Deck
