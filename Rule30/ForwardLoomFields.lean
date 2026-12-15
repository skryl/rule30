import Rule30.ForwardLoomCounters
import Rule30.ForwardLoomTrace

/-!
A direct encoding of literal binary source tapes on the lifted family.
The parser looks for the first blank aligned triple. It counts each
field independently and never compares the two counts.
-/
namespace Rule30.ForwardLoom.Shutter
open Rotor.Front.Pair.Compass

def fields : List Bool → Nat × Nat
  | a::b::c::w =>
    if a || b || c then
      let p := fields w
      (p.1+1,p.2)
    else (0,w.length/9)
  | _ => (0,0)

theorem parse (w : Triad.Word) (u : List Bool) :
    fields (Trim.input w++[false,false,false]++u)=(w.length,u.length/9) := by
  induction w with
  | nil => simp [Trim.input,fields]
  | cons a w ih =>
    have h : Trim.input (a::w)=Trim.letter a++Trim.input w := by simp [Trim.input]
    rw [h,List.append_assoc,List.append_assoc (Trim.letter a)]
    rw [List.append_assoc] at ih
    simp only [List.cons_append,List.nil_append] at ih
    rw [Trim.letter]
    split
    · simp [fields,ih]
    split <;> simp [fields,ih]

theorem powers (n m : Nat) : fields (Source.tape n m)=(4^n,4^m) := by
  rw [Source.tape,parse,Trim.sizeLevel,Source.right_length]
  congr 1
  omega

def read (w : List Bool) := ((fields w).1.log2/2,(fields w).2.log2/2)

private theorem log (n : Nat) : (4^n:Nat).log2/2=n := by
  have e : 4^n=2^(2*n) := by rw [Nat.pow_mul]
  rw [e]
  have y : 2^(2*n)≠0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have a := (Nat.le_log2 y).mpr (Nat.le_refl _)
  have b := (Nat.log2_lt y).mpr (by
    rw [Nat.pow_succ];omega : 2^(2*n)<2^(2*n+1))
  omega

theorem decode (n m : Nat) : read (Source.tape n m)=(n,m) := by
  rw [read,powers]
  dsimp only
  rw [log,log]

/-- The sum of the two levels supplies padding on the two exteriors.
Removing it leaves the very same bi-infinite row. -/
def reader : Encoding where
  left := (machine 0).left
  right := (machine 0).right
  start w := -↑(span ((read w).1+(read w).2))
  data w := patch ((read w).1+(read w).2) (read w).1 (read w).2

theorem row (n m : Nat) : reader.row (Source.tape n m)=layout (n+m) n m := by
  have h (w : List Bool) : reader.row w=layout ((read w).1+(read w).2) (read w).1 (read w).2 := by
    funext i
    simp only [reader,layout,Encoding.row,machine]
  rw [h,decode]

variable {N n m : Nat}

theorem independent (a : n≤N) (b : m≤N) (i : Int) :
    layout N n m i=if i≤0 then west (closeAt m) i else decide (i=↑(arrive n)) := by
  split
  · rename_i lo
    exact lowerCell b n i lo
  by_cases hi : i≤arrive N
  · exact upperCell _ _ _ i (by omega) hi
  rw [layout,Encoding.row,if_neg (show ¬i<(machine N).start (patch N n m) by
    change ¬i< -↑(span N);omega)]
  simp only [machine,patch,List.length_append,(widths N n m).1,(widths N n m).2]
  rw [dif_neg (by omega),decide_eq_false (by dsimp [arrive] at *;omega)]
  have single (j : Nat) : (machine 0).right.read j=false := by
    change (⟨[false],by decide⟩ : Period).read j=false
    simp [Period.read]
  exact single _

theorem same (a : n≤N) (b : m≤N) :
    reader.row (Source.tape n m)=layout N n m := by
  rw [row]
  funext i
  rw [independent (N:=n+m) (n:=n) (m:=m) (by omega) (by omega),independent a b]

theorem command (n m : Nat) :
    (detector.eventually (reader.row (Source.tape n m)) ↔ Trim.fires (Source.tape n m)) ∧
    ((∃ t, temporal (reader.row (Source.tape n m)) t) ↔ Trim.fires (Source.tape n m)) := by
  rw [row,Source.exact]
  have h := installed (N:=n+m) (n:=n) (m:=m) (by omega) (by omega)
  exact ⟨h.exact,h.trace⟩

theorem synchronized (n m k : Nat) (a : k≤n) (b : k≤m) :
    Triad.view Trim.exampleTable rfl (iterateSource Trim.exampleTable.advance
      (Trim.exampleTable.start (Source.tape n m)) k)=Source.state (n-k) (m-k) ∧
    Counters (run (reader.row (Source.tape n m)) (137*k)) (n-k) (m-k) ∧
    ∀ s<137*k, ¬detector.fires (run (reader.row (Source.tape n m)) s) := by
  rw [Triad.along,Source.start,row]
  exact physical (N:=n+m) (by omega) (by omega) k a b

theorem tie (n i : Nat) :
    Triad.view Trim.exampleTable rfl (iterateSource Trim.exampleTable.advance
      (Trim.exampleTable.start (Source.tape n n)) (n+1+i))=(1,[1,1,1]) := by
  have e := (synchronized n n n (by omega) (by omega)).1
  rw [Triad.along,Source.start,Nat.sub_self] at e
  change iterateSource (Triad.step Trim.exampleCode) (Source.state n n) n=Source.state 0 0 at e
  rw [Triad.along,Source.start]
  have plus (x : Triad.State) (k j : Nat) :
      iterateSource (Triad.step Trim.exampleCode) x (k+j)=
      iterateSource (Triad.step Trim.exampleCode)
        (iterateSource (Triad.step Trim.exampleCode) x k) j := by
    induction k generalizing x with
    | zero => rw [Nat.zero_add];rfl
    | succ k ih => rw [Nat.succ_add];exact ih _
  change iterateSource (Triad.step Trim.exampleCode) (Source.state n n) (n+1+i)=_
  rw [Nat.add_assoc,plus,e,Nat.add_comm 1 i,iterateSource]
  change iterateSource (Triad.step Trim.exampleCode) (1,[1,1,1]) i=_
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem rejection (n m : Nat) (a : m≤n) :
    let x := reader.row (Source.tape n m)
    run x (closeAt m) 0=true ∧ run x (closeAt m+1) 0=true ∧
    run x (closeAt m+2) 0=true ∧
    ∀ s, ¬detector.fires (run x s) ∧ ¬temporal x s := by
  rw [row]
  have h := installed (N:=n+m) (n:=n) (m:=m) (by omega) (by omega)
  have f := Waiting.reject h (by dsimp [closeAt,arrive];omega)
  exact ⟨f.1,f.2.1,f.2.2.1,fun s => ⟨h.never a s,f.2.2.2 s⟩⟩

theorem generated (n m : Nat) (a : n<m) :
    let x := reader.row (Source.tape n m)
    Trim.event (Source.tape n m) (n+1) ∧
    (∀ i≤n, ¬Trim.event (Source.tape n m) i) ∧
    First x (137*(n+1)+64) ∧ temporal x (137*(n+1)+66) ∧
    ∀ s<137*(n+1)+66, ¬temporal x s := by
  rw [row]
  have h := installed (N:=n+m) (n:=n) (m:=m) (by omega) (by omega)
  have f := Waiting.accept h (by dsimp [closeAt,arrive];omega) (by dsimp [arrive];omega)
  exact ⟨(Source.first a).1,(Source.first a).2,h.first a,f⟩

end Rule30.ForwardLoom.Shutter
