import Rule30.PentaTollEastStrikeGridFifoOrderTrace

/-! A self-delimiting decoder of the current command number. Its
arguments are the present row and the position of the rightmost one,
expressed as a displacement from 8. It has no run history or input
parameter. The strip and the work to read it grow with that position. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Record
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 720

def closed (x : Row) (t : Nat) : Bool :=
  let k := t/524288
  if k=0 then false
  else if (input x t).length<k then true
  else ((sample (Ledger.old x t (524288*(k-1)))).getD (false,false)).2

def possible : Config → Nat → Bool
  | _,0 => true
  | c,n+1 => !(c.tape.isEmpty) && possible (CTS.next c) n

def boundary (x : Row) (t : Nat) : Option Nat :=
  if closed x t then
    let w := input x t
    let k := rank w t
    if time w k=t ∧ possible (CTS.initial program w) k=true then some k else none
  else if t%524288=0 then some (t/524288) else none

variable {x : Row} {w v : Word} {c : Config} {n t k : Nat}

theorem closing (h : Strip x (run (encoding.row w) t) t) :
    closed x t=true ↔ 0<t/524288 ∧ w.length≤t/524288 := by
  unfold closed
  dsimp only
  by_cases z : t/524288=0
  · simp [z]
  rw [if_neg z,read h,List.length_take]
  by_cases v : w.length<t/524288
  · rw [if_pos (by omega)]
    exact iff_of_true rfl (by omega)
  rw [if_neg (by omega),old h (by omega),original (by omega)]
  change decide (w.length=t/524288-1+1)=true ↔ _
  rw [decide_eq_true_eq]
  omega

theorem Reach.next : Reach c (n+1) ↔ ¬CTS.halted c ∧ Reach (CTS.next c) n := by
  constructor
  · intro h
    exact ⟨h 0 (by omega),h.shift⟩
  rintro ⟨h,v⟩ (_|j) l
  · exact h
  exact v j (by omega)

theorem can (c : Config) (n : Nat) : possible c n=true ↔ Reach c n := by
  induction n generalizing c with
  | zero => exact iff_of_true rfl (fun _ l => False.elim (by omega))
  | succ n ih =>
    rw [possible,Bool.and_eq_true,ih,Reach.next]
    simp [CTS.halted]

theorem reaches (p : Bool) (l : n≤w.length) : Reach (config p w) n := by
  induction n generalizing p w with
  | zero => exact fun _ h => False.elim (by omega)
  | succ n ih =>
    cases w with
    | nil => simp at l
    | cons b v =>
      rw [Reach.next,one]
      refine ⟨(fun e => nomatch (show b::v=[] from e)),ih _ ?_⟩
      rw [List.length_cons] at l
      rw [List.length_append]
      omega

theorem literals (b q : Bool) (m : Mode) (r : Script) (d : Nat) (v : Word)
    (l : n<(b::v).length) :
    date d q (⟨.literal b,m⟩::(fixed .hold v ++ r)) n=524288*n := by
  induction n generalizing b m q v with
  | zero => rfl
  | succ n ih =>
    cases v with
    | nil => simp at l
    | cons a v =>
      rw [advance rfl]
      change 524288+date d _ (⟨.literal a,.hold⟩::(fixed .hold v ++ r)) n=_
      rw [ih _ _ _ _ (by simpa using l)]
      omega

theorem startTime (l : n<w.length) : time w n=524288*n := by
  cases w with
  | nil => simp at l
  | cons b v =>
    rw [time]
    generalize slack (b::v)=d
    simp only [compile,frontPass,List.append_assoc,List.cons_append,List.nil_append]
    exact literals b false .save _ d v l

theorem early (e : t/524288=0 ∨ t/524288<w.length) :
    (t%524288=0 ∧ t/524288=n) ↔ Reach (CTS.initial program w) n ∧ t=time w n := by
  constructor
  · intro h
    by_cases z : n=0
    · subst n
      exact ⟨fun _ b => False.elim (by omega),by rw [first];omega⟩
    exact ⟨reaches false (by omega),by rw [startTime (by omega)];omega⟩
  rintro ⟨_,b⟩
  by_cases a : n<w.length
  · rw [startTime a] at b
    omega
  have x := afterInput (show w.length≤n by omega)
  by_cases j : n=0
  · subst n
    rw [first] at b
    omega
  cases w with
  | nil =>
    have y : time [] n=524288*slack []+7*n := by
      change date (slack []) false [] n=_
      rw [date,if_neg j]
    have z : slack []=7 := rfl
    rw [y,z] at b
    simp at e
    omega
  | cons b v =>
    rw [List.length_cons] at e x
    omega

theorem identify (h : Strip x (run (encoding.row w) t) t) :
    boundary x t=some n ↔ Reach (CTS.initial program w) n ∧ t=time w n := by
  by_cases z : closed x t=true
  · have a := (closing h).mp z
    unfold boundary
    rw [if_pos z,retained (by omega) h]
    dsimp only
    constructor
    · split
      · rename_i l
        intro y
        cases y
        exact ⟨(can _ _).mp l.2,l.1.symm⟩
      simp
    rintro ⟨u,v⟩
    rw [v,count,if_pos ⟨rfl,(can _ _).mpr u⟩]
  rw [boundary,if_neg z]
  rw [closing h] at z
  rw [←early (by omega : t/524288=0 ∨ t/524288<w.length)]
  split <;> simp_all

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Record
