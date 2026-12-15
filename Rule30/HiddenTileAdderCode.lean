import Rule30.HiddenTileAdder
import Rule30.Simulation

/-!
A finite installation of the half-adder. Both tails have period 26.
Each input swaps one adjacent pair. The launch cell and all the other
sites of the carrier are independent of both inputs.
-/
namespace Rule30.HiddenTile.Phase
open Ruler (frame)

theorem senderBits : ∀ a, ∀ i : Fin 182,
    (head a).testBit i.val =
      if i.val=37 then true else
      if i.val<26 then (tile a).testBit i.val else (tile false).testBit (i.val%26) := by
  decide +kernel

theorem changed : ∀ i : Fin 26,
    (tile false).testBit i.val≠(tile true).testBit i.val ↔ i.val=24 ∨ i.val=25 := by
  decide +kernel

theorem first (n : Nat) (b : Bool) (i : Int) :
    seed n false b i≠seed n true b i ↔ i=start n-2 ∨ i=start n-1 := by
  have p : port n<start n-26 := by unfold port lip;omega
  rw [seed,seed]
  by_cases v : i<port n
  · rw [if_pos v,if_pos v]
    simp only [ne_eq,not_true_eq_false,false_iff];omega
  rw [if_neg v,if_neg v,source,source]
  by_cases l : i<start n-26
  · rw [if_pos l,if_pos l]
    simp only [ne_eq,not_true_eq_false,false_iff];omega
  rw [if_neg l,if_neg l]
  by_cases u : i<start n+156
  · rw [if_pos u,if_pos u]
    let k := (i-(start n-26)).toNat
    have w (a : Bool) := senderBits a ⟨k,by unfold k;omega⟩
    dsimp only at w
    rw [w,w]
    by_cases a : k<26
    · simp only [if_neg (show k≠37 by omega),if_pos a]
      have e := changed ⟨k,a⟩
      dsimp only at e
      rw [e]
      unfold k;omega
    simp only [if_neg a,ne_eq,not_true_eq_false,false_iff]
    unfold k at a;omega
  rw [if_neg u,if_neg u]
  simp only [ne_eq,not_true_eq_false,false_iff];omega

theorem second (n : Nat) (a : Bool) (i : Int) :
    seed n a false i≠seed n a true i ↔ i=port n-2 ∨ i=port n-1 := by
  rw [seed,seed]
  by_cases v : i<port n
  · rw [if_pos v,if_pos v,braid,braid,Station.labels,Station.labels]
    by_cases z : (i-port n)/26= -1
    · rw [decide_eq_true z,Bool.false_and,Bool.true_and,lane,lane]
      let k := ((i-port n)%26).toNat
      have e := changed ⟨k,by unfold k;omega⟩
      change (tile false).testBit k≠(tile true).testBit k ↔ _
      rw [e];dsimp only [k];omega
    rw [decide_eq_false z,Bool.false_and,Bool.true_and]
    simp only [ne_eq,not_true_eq_false,false_iff];omega
  rw [if_neg v,if_neg v]
  simp only [ne_eq,not_true_eq_false,false_iff];omega

def edge (n : Nat) := port n-26
def input (n : Nat) (a b : Bool) := a::b::List.replicate n false
def patch (n : Nat) (a b : Bool) :=
  List.ofFn fun i : Fin (start n+26-edge n).toNat => seed n a b (edge n+↑i.val)

def code : Encoding where
  left := ⟨List.ofFn fun i : Fin 26 => (tile false).testBit (25-i.val),by simp⟩
  right := ⟨List.ofFn fun i : Fin 26 => (tile false).testBit i.val,by simp⟩
  start := fun w => edge w.tail.tail.length
  data := fun w => patch w.tail.tail.length (w.head?.getD false) (w.tail.head?.getD false)

theorem top (n : Nat) (a b : Bool) (i : Int) (l : start n+26≤i) :
    seed n a b i=(tile false).testBit ((i-start n)%26).toNat := by
  rw [seed,if_neg (by unfold port lip;omega),source,if_neg (by omega)]
  split
  · rename_i u
    have z := senderBits a ⟨(i-(start n-26)).toNat,by omega⟩
    dsimp only at z
    rw [z,if_neg (by omega),if_neg (by omega)]
    congr 1;omega
  rfl

theorem encoded (n : Nat) (a b : Bool) : code.row (input n a b)=seed n a b := by
  funext i
  rw [Encoding.row]
  simp only [code,input,List.tail_cons,List.head?_cons,Option.getD_some,List.length_replicate]
  split
  · rename_i hi
    rw [seed,if_pos (by unfold edge at hi;omega),braid,Station.labels,
      decide_eq_false (by unfold edge at hi;omega),Bool.and_false,lane]
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    change (tile false).testBit _=(tile false).testBit _
    congr 1;unfold edge at *;omega
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn,List.length_replicate]
    rw [show edge n+↑(i-edge n).toNat=i by omega]
  rename_i high
  simp only [patch,List.length_ofFn] at high
  have h : edge n<start n := by unfold edge port lip;omega
  rw [top _ _ _ _ (by omega)]
  simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,patch]
  congr 1;omega

theorem passage (n : Nat) (a b : Bool) (k : Nat) (hk : k≤n+1) :
    run (code.row (input n a b)) (68*(k+1)) (start n-10*↑(k+1)+5)=a := by
  rw [encoded]
  obtain ⟨y,h,s⟩ := (installed n a b).1
  have p := Ruler.same s (68*(k+1)) (start n-78*↑(k+1)+5) (by unfold port lip;omega)
  rw [frame,frame,show start n-78*↑(k+1)+5+↑(68*(k+1))=start n-10*↑(k+1)+5 by omega] at p
  rw [p]
  exact h.read k

theorem compute (n : Nat) (a b : Bool) :
    let x := code.row (input n a b)
    run x (time n) 1=(a ^^ b) ∧
    run x (time n+1) 0=(a && b) ∧ run x (time n+1) 1=(a ^^ b) ∧
    ∀ c, step (replace (run x (time n)) c) 0=((a || b) && !c) := by
  rw [encoded]
  have h := installed n a b
  exact ⟨h.intermediate.2.2.1,h.add.1,h.add.2,h.dependence⟩

end Rule30.HiddenTile.Phase
