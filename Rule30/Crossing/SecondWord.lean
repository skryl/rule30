import Rule30.Crossing.SecondArray

/-!
A sequence of selectors a with independently supplied changes b.
The incoming bit is used late at the first address of each record.
It changes one of two writes at the following address, chosen by a.
The last five steps update the running bit by b. No selector or
change needs to depend on any incoming or outgoing state.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves
open Switch (Pair)

def rest (a b : Bool) : List Pair :=
  [(!a,true),(a,true),(a,true),(b,true),(false,true),(true,true)]

def block (a b : Bool) := (a,true)::rest a b

def layout : List Pair → List Pair
  | [] => []
  | p::ps => block p.1 p.2 ++ layout ps

def parity (v : Bool) : List Pair → Bool
  | [] => v
  | p::ps => parity (v ^^ p.2) ps

theorem length (ps : List Pair) : (layout ps).length = 7*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [layout,List.length_append,ih,List.length_cons,show (block p.1 p.2).length=7 from rfl]
    omega

theorem append (ps qs : List Pair) : layout (ps++qs) = layout ps ++ layout qs := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.cons_append,layout,layout,ih,List.append_assoc]

theorem return_bit (a b v : Bool) :
    send (router a v) (rest a b) = (true,v ^^ b) := by
  cases a <;> cases b <;> cases v <;> decide +kernel

theorem routed (a v : Bool) : next (true,v) (a,true) = router a v := by
  cases a <;> cases v <;> decide

theorem carried (v : Bool) (ps : List Pair) :
    send (true,v) (layout ps) = (true,parity v ps) := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [layout,send_append,block,send,routed,return_bit,parity,ih]

theorem opposite (v : Bool) (ps : List Pair) :
    parity (!v) ps = !(parity v ps) := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [parity,parity,show ((!v) ^^ p.2)= !(v ^^ p.2) by simp,ih]

theorem entered (v : Bool) (as ps : List Pair) :
    Ready (stage (seed (true,v) (layout (as++ps))) (7*as.length))
      (true,parity v as) (layout ps) := by
  have t := reached (true,v) (layout as) (layout ps)
  rw [←append,length,carried] at t
  exact t

/-- An arbitrary change to the current high result persists through
all later records, with exactly the specified update bits applied. -/
theorem continued {x : Row} {v a b : Bool} {as ps : List Pair}
    (h : Ready x (true,v) (layout ((a,b)::(as++ps)))) (m : Bool) :
    Ready (stage (out x clean (false,m)) (6+7*as.length))
      (true,parity (v ^^ m ^^ b) as) (layout ps) := by
  rw [layout,append,block,List.cons_append] at h
  have q := forwarding h false m
  simp only [Bool.not_false,Bool.and_true] at q
  have z := q.through (rest a b)
  rw [return_bit] at z
  have r := z.through (layout as)
  rw [length,carried,←stage_add] at r
  exact r

def spread (v : Bool) (ps : List Pair) := board (true,v) (layout ps)

theorem source_bit (ps : List Pair) :
    spread true ps = Switch.tap (spread false ps) 4 true := by
  funext j
  by_cases hi : 5 < j
  · have a : spread true ps j = false := (fixed_tails _ _).2 j hi
    have b : spread false ps j = false := (fixed_tails _ _).2 j hi
    simp [Switch.tap,a,b,show j≠4 by omega]
  by_cases lo : j<0
  · simp [spread,board,seed,lo,Switch.tap,show j≠4 by omega]
  have p : ∀ i : Fin 6, (Switch.packet true true).testBit i.val =
      ((Switch.packet true false).testBit i.val ^^ decide (i.val=4)) := by decide +kernel
  simp only [spread,board,seed,if_neg lo,Switch.tap,Bool.and_true]
  simpa [show (j.toNat=4) ↔ j=4 by omega] using p ⟨j.toNat,by omega⟩

/-- A single changed initial cell reaches all addressed records on
one orbit. Every following pair receives the result in the phase
selected by that record. The same source is reused through the word. -/
theorem fanout (v : Bool) (as : List Pair) (a b : Bool) (ps : List Pair)
    (n : Nat) (le : 7*as.length+1 ≤ n) :
    let x := spread v (as++(a,b)::ps)
    let i := 7*as.length
    let k := parity v as
    Switch.bank (view x n i 0) a true ∧
    Switch.bank (view x n i 15) (!a) false ∧
    view x n i 18 12 = k ∧
    Switch.bank (view x n i 23) (!a) k ∧
    Switch.bank (view x n (i+1) 0) (!a) true ∧
    view x n (i+1) 15 4 = (!a && k) ∧
    view x n (i+1) 23 4 = !(a && k) := by
  let terms := rest a b ++ layout ps
  let tail := [(a,true),(a,true),(b,true),(false,true),(true,true)] ++ layout ps
  have eq : layout (as++(a,b)::ps) = layout as ++ (a,true)::terms := by
    rw [append,layout,block,List.cons_append]
  have eq2 : layout (as++(a,b)::ps) =
      (layout as ++ [(a,true)]) ++ (!a,true)::tail := by rw [eq,List.append_assoc];rfl
  have p := marked (true,v) (layout as) (a,true) terms n (by rw [length];omega)
  rw [length,←eq,carried] at p
  have q := synchronized (true,v) (layout as ++ [(a,true)]) (!a,true) tail n
    (by simpa [length] using le)
  rw [List.length_append,length,List.length_singleton,←eq2,send_append,carried,send,
    routed,send] at q
  have r := p.2
  have w := r.next
  have z := r.control
  rw [second,advance] at w
  rw [advance] at z
  have s := q.2.1.cells.2.2.2.2.1
  have t := q.2.2.1.cells.2.2.2.2.1
  have e (k : Bool) :
      (true ^^ (router a k).1) = (!a && k) ∧
      (true ^^ (router a k).1 ^^ ((router a k).1 && (router a k).2)) = !(a && k) := by
    cases a <;> cases k <;> decide
  simp only [earlier,later,clean,Bool.xor_false] at s t
  rw [(e _).1] at s
  rw [(e _).2] at t
  exact ⟨p.1,r.packet,z,by simpa [spread] using w,q.1,s,t⟩

end Rule30.PhaseReader.Memory.Route.Waves
