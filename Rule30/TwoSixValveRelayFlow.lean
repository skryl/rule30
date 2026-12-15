import Rule30.TwoSixValveRelayPort

/-!
Put the handoff after the first output digit. The continuation
reads the rest of the active record from the current physical row.
All remaining output digits again come from the 17-site gate.
-/
namespace Rule30.Two.Six.Valve.Relay
open Ray.Field (Board)
open Log (Holds address cell)

structure Stage where
  out : Port
  offset : Nat
  mode : Mode
  previous : Nat
  next : Nat
  remain : Nat

def stage (s : Board) (o : Nat) (mode : Mode) (i n : Nat) :=
  let b := cell s o i
  let c := if n=0 then 0 else cell s o (i+1)
  Stage.mk (port s o mode 0 b c) o mode b (i+1) n

def Stage.run (q : Stage) (e : Bool) :=
  ALU.flow (q.out.finish e) q.offset q.mode q.previous q.next q.remain

def modify (e : Bool) : List Nat → List Nat
  | [] => []
  | d::ds => value d e::ds

structure Passed (s t r : Board) (o : Nat) (w : List Nat) : Prop extends Result s t o w where
  later : ∃ k, 0<k ∧ t=r.after k

variable {o a b : Nat} {s : Board} {w xs tail : List Nat}

private theorem head_cell (h : Holds s o (w++(b::xs)++tail)) : cell s o w.length=b := by
  rw [h.word _ (by simp),List.getElem_append_left (by simp),
    List.getElem_append_right (Nat.le_refl _)]
  simp

private theorem right (h : Holds s o (w++(b::xs)++tail)) :
    (if xs.length=0 then 0 else cell s o (w.length+1))=data xs 0 := by
  cases xs with
  | nil => rfl
  | cons c xs =>
    rw [if_neg (by simp),h.word _ (by simp),List.getElem_append_left (by simp),
      List.getElem_append_right (by omega)]
    simp [data,Nat.add_sub_cancel_left]

theorem affects {e : Bool} {xs : List Nat} (a : Allowed xs) : Allowed (modify e xs) := by
  cases xs with
  | nil => exact a
  | cons b xs =>
    intro i
    cases i with
    | zero => exact values (show b<6 from a 0) e
    | succ i => exact a (i+1)

theorem usual_flow (h : Holds s o (w++(b::xs)++tail)) (a : Allowed (b::xs))
    (l : 10≤address o (w++(b::xs)++tail).length) (r : Head s) (mode : Mode) :
    (stage s o mode w.length xs.length).run false=ALU.flow s o mode 0 w.length (b::xs).length := by
  have u : b<6 := a 0
  have v : data xs 0<6 := a 1
  rw [List.length_cons,ALU.flow,stage,Stage.run]
  simp only [head_cell h,right h,usual h l r mode (by decide : 0<6) u v]

theorem arrival (h : Holds s o (w++(b::xs)++tail)) (a : Allowed (b::xs))
    (l : 10≤address o (w++(b::xs)++tail).length) (r : Head s) (mode : Mode) :
    ∃ k, 0<k ∧ (stage s o mode w.length xs.length).out.row=s.after k := by
  have u : b<6 := a 0
  have v : data xs 0<6 := a 1
  have z : gate mode 0 b (data xs 0)<7 := Nat.lt_trans (bounded mode (by decide) u) (by decide)
  exact ⟨_,(h.cost z).1,by
    simp only [stage,head_cell h,right h,wired h l r mode (by decide : 0<6) u v];rfl⟩

theorem continued (h : Holds s o (w++(b::xs)++tail)) (a : Allowed (b::xs))
    (l : 10≤address o (w++(b::xs)++tail).length) (r : Head s) (mode : Mode) (e : Bool) :
    let q := stage s o mode w.length xs.length
    Passed s (q.run e) (q.out.input e) o
      ((w++(b::xs)++tail)++modify e (sweep mode 0 (b::xs))) := by
  have u : b<6 := a 0
  have v : data xs 0<6 := a 1
  let x := port s o mode 0 b (data xs 0)
  let t := x.finish e
  let d := value (gate mode 0 b (data xs 0)) e
  have f : Result s t o ((w++(b::xs)++tail)++[d]) :=
    both h l r mode (by decide) u v e
  have g : Holds t o ((w++[b])++xs++(tail++[d])) := by
    simpa only [List.append_assoc,List.singleton_append] using f.word
  have y : Allowed xs := fun j => a (j+1)
  have k : 10≤address o ((w++[b])++xs++(tail++[d])).length := by
    simp only [address,List.length_append,List.length_cons,List.length_singleton] at l ⊢
    omega
  have z := (ALU.flow_eq g y u mode f.head k).trans (Log.flow_correct g y u mode)
  rw [List.length_append,List.length_singleton] at z
  have legal : Allowed (sweep mode b xs) := fun i => Six.safe mode a (i+1)
  have m := f.word.sent (Log.digits_legal legal)
  obtain ⟨j,n,_,stamp⟩ := m.time
  obtain ⟨i,c⟩ := x.physical e
  have q := Six.length mode b xs
  simp only [Stage.run,stage,head_cell h,right h,sweep,modify]
  rw [z]
  constructor
  · refine ⟨?_,?_,?_⟩
    · rw [stamp];exact f.head.after f.word.good _
    · intro j p
      exact (m.keep j (by unfold address;omega)).trans (f.keep j p)
    · simpa only [List.append_assoc,List.singleton_append,d] using m.result
  exact ⟨i+j,by omega,by rw [←Log.after_add,←c];exact stamp⟩

end Rule30.Two.Six.Valve.Relay
