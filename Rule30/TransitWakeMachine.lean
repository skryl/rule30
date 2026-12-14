import Rule30.TransitWakeCompiler

/-!
The accumulator at j receives an arbitrary list of two-input Boolean
updates. Seven further ticks leave the answer there and put the
entire lower half-line into the requested register state. The same
program works for either input and any right continuation.
-/
namespace Rule30.Transit.Wake
open Carrier (ray Agree)
open Commands (Tail)
open West (shift)
open West.Gates (Instruction Loaded acc script result)

def entry (j : Int) (w : List Instruction) (y : Row) : Row :=
  fun k => if k≤j-15 then compile (j-15) (script w) (fill j 7 y) k else false

def duration (w : List Instruction) := 16*w.length+7

variable {x y : Row} {j : Int} {t n : Nat} {w u v : List Instruction}

theorem entry.zero (j : Int) (w : List Instruction) (y : Row) :
    entry j w y (j-1)=false := if_neg (by omega)

theorem entry.tail (room : 15≤j) (h : Tail y n (t+duration w)) :
    Tail (entry j w y) (n+duration w) t := by
  have f : Tail (fill j 7 y) (n+7) (t+(script w).length) := by
    have g := compile.left (c:=j-1) (y:=y) (t:=t+(script w).length) (n:=n) (by omega)
      (List.replicate 7 (false,false))
    rw [List.length_replicate] at g
    exact g (by rwa [West.Gates.length,Nat.add_assoc])
  have q := compile.left (c:=j-15) (by omega) (script w) f
  rw [West.Gates.length,show n+7+16*w.length=n+duration w by unfold duration;omega] at q
  intro k lo
  rw [entry,if_pos (by omega)]
  exact q k lo

theorem loaded (h : Agree (j-1) x (entry j w y)) :
    Loaded (shift x (j-15)) (acc (x j)) := by
  intro i lt
  by_cases f : i=14
  · subst i
    rw [shift,show (↑(14:Nat):Int)+1+(j-15)=j by omega]
    exact (show ∀ v : Bool, v=(acc v).testBit 14 by decide) _
  rw [shift,h _ (by omega),entry,if_neg (by omega)]
  exact (show ∀ v : Bool, ∀ k : Fin 14, false=(acc v).testBit k.val by decide) _
    ⟨i,by omega⟩

theorem checkpoint (h : Agree (j-1) x (entry j (u++v) y)) :
    let z := ray x (16*u.length)
    Agree (j-15) z (compile (j-15) (script v) (fill j 7 y)) ∧
      Loaded (shift z (j-15)) (acc (result u (x j))) ∧ z j=result u (x j) := by
  have a : Agree (j-15) x (compile (j-15) (script (u++v)) (fill j 7 y)) :=
    fun k l => (h k (by omega)).trans (if_pos l)
  have eq : script (u++v)=script u++script v := by simp [script,List.flatMap_append]
  rw [eq,compile.join] at a
  obtain ⟨left,b⟩ := compile.gates a (loaded h)
  rw [West.Gates.compute,West.Gates.length] at b
  rw [West.Gates.length] at left
  refine ⟨left,b,?_⟩
  have v := b.value
  rwa [shift,show (15:Int)+(j-15)=j by omega] at v

theorem execute (h : Agree (j-1) x (entry j w y)) :
    Agree (j-1) (ray x (duration w)) y ∧ ray x (duration w) j=result w (x j) := by
  obtain ⟨a,b,d⟩ := checkpoint (v:=[]) (u:=w) (by rw [List.append_nil];exact h)
  have g : Agree (j-1) (ray x (16*w.length)) (fill j 7 y) := by
    intro k l
    by_cases e : k≤j-15
    · exact a k e
    have low := b.blank (k-(j-15)) (by omega) (by omega)
    rw [shift,Int.sub_add_cancel] at low
    exact low.trans (fill.zero _ _ _ _ (by omega) (by omega)).symm
  rw [duration,Carrier.add]
  exact ⟨(fill.release g).1,(fill.release g).2.trans d⟩

end Rule30.Transit.Wake
