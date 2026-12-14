import Rule30.PortWriteTape

/-!
Install an arbitrary finite list of writes with the same fixed
periods for every program and every initial memory.
-/

namespace Rule30.PortWrite
open Carrier
open Commands (Tail restore)

def finish (cs : List Card) : Row :=
  fun i => run background (ticks cs) (i-extent cs)

def load (z : Row) (v : Bits) : Row := fun i =>
  if i≤0 then z i else v (i-1).toNat

def blankPad (w : List Bool) : Bits := fun i => w[i]?.getD false

def seed (cs : List Card) (v : Bits) : Row :=
  load (compile cs (finish cs)) v

theorem supplied (z : Row) (v : Bits) : Agree 0 (load z v) z := by
  intro j hj
  rw [load,if_pos hj]

theorem loaded (z : Row) (v : Bits) : read (load z v)=v := by
  funext i
  simp [load,read] <;> omega

theorem execute (cs : List Card) (v : Bits) :
    read (move (seed cs v) (ticks cs) (extent cs))=applyCards cs v := by
  unfold seed
  rw [(ready (supplied (compile cs (finish cs)) v)).2,loaded]

theorem rewind {x : Row} {n k t : Nat} (h : Tail (ray x k) n (t+k)) :
    Tail x (n+k) t := by
  induction k generalizing x t with
  | zero =>
    have e : ray x 0=x := by funext i; simp [ray,run]
    rwa [e] at h
  | succ k ih =>
    rw [Nat.add_comm k 1,add,← Nat.add_assoc t] at h
    exact restore (ih h)

theorem tail (cs : List Card) (v : Bits) :
    Tail (seed cs v) (extent cs+ticks cs) 0 := by
  apply rewind
  intro j hj
  have h := (ready (supplied (compile cs (finish cs)) v)).1
    (-↑j+↑(extent cs)-↑(ticks cs)) (by omega)
  rw [move,finish,show -↑j+↑(extent cs)-↑(ticks cs)-↑(extent cs) =
       -↑j-↑(ticks cs) by omega] at h
  rw [Commands.edge,Nat.zero_add]
  exact h

def length (cs : List Card) := 28*(extent cs+ticks cs)

def encoding (program : List Bool → List Card) (input : List Bool → List Bool) :
    Encoding where
  left := ⟨List.ofFn fun i : Fin 28 => background (-↑i.val),by simp⟩
  right := ⟨[false],by decide⟩
  start w := 1-(length (program w) : Int)
  data w := (List.ofFn fun i : Fin (length (program w)) =>
    compile (program w) (finish (program w)) (-↑i.val)).reverse ++ input w

theorem encoding_eq (p : List Bool → List Card) (u : List Bool → List Bool)
    (w : List Bool) :
    (encoding p u).row w = seed (p w) (blankPad (u w)) := by
  funext j
  simp only [Encoding.row,encoding,List.length_append,List.length_reverse,
    List.length_ofFn,List.get_eq_getElem]
  split
  · rename_i lo
    have eq := tail (p w) (blankPad (u w)) (-j).toNat (by unfold length at lo; omega)
    simp only [Commands.edge,ray,run,Int.ofNat_zero,Int.sub_zero] at eq
    rw [show -(↑(-j).toNat:Int)=j by omega] at eq
    rw [eq]
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,background,length]
    unfold length at lo
    congr 2 <;> omega
  rw [seed,load]
  by_cases e : j≤0
  · rw [if_pos e,dif_pos (by omega), List.getElem_append_left (by simp only [List.length_reverse,List.length_ofFn];omega),List.getElem_reverse,List.getElem_ofFn]
    simp only [List.length_ofFn]
    congr 1
    omega
  rw [if_neg e,blankPad]
  split
  · rename_i k
    rw [List.getElem_append_right (by simp only [List.length_reverse,List.length_ofFn];omega),
      List.getElem?_eq_getElem (by omega)]
    dsimp only [Option.getD]
    congr 1
    simp only [List.length_reverse,List.length_ofFn]
    omega
  rw [List.getElem?_eq_none (by omega)]
  simp [Period.read]

end Rule30.PortWrite
