import Rule30.PentaTollEastStrikeGridFifoOrderBoundary

/-! Every generated command, including the exact unbounded multiplicity,
can be decoded from the strip of a single current row. The literal head
is a separate constant-size physical observation. The unbounded decoder
is never needed to recognize a plate. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Record
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 700

def state (w : Word) (n : Nat) := iterateSource CTS.next (CTS.initial program w) n
def row (w : Word) (n : Nat) := run (encoding.row w) (time w n)

def recover (x : Row) (t : Nat) : Config :=
  let w := input x t
  state w (rank w t)

variable {x : Row} {w v : Word} {c : Config} {n t k : Nat}

theorem recorded (l : w.length≤n) (h : Strip x (row w n) (time w n)) :
    recover x (time w n)=state w n := by
  rw [recover,retained (afterInput l) h]
  exact congrArg (state w) (count w _)

theorem exactState (l : w.length≤n) : recover (row w n) (time w n)=state w n :=
  recorded l (fun _ _ _ => rfl)

theorem readHead (u : Reach (CTS.initial program w) n) (g : ¬CTS.halted (state w n)) :
    Growth.read (row w n)=(state w n).tape.headD false := head (aligned u).2 g

theorem physical (h : Strip x (run (encoding.row w) t) t) (l : w.length≤n)
    (a : boundary x t=some n) :
    recover x t=state w n ∧ Still (encoding.row w) t ∧
      Journey (recover x t) (run (encoding.row w) t) ∧
      (¬CTS.halted (recover x t) →
        Growth.read (run (encoding.row w) t)=(recover x t).tape.headD false) := by
  obtain ⟨u,rfl⟩ := (identify h).mp a
  rw [recorded l h]
  exact ⟨rfl,(aligned u).1,(aligned u).2,readHead u⟩

theorem following (c : Config) (n : Nat) :
    CTS.next (iterateSource CTS.next c n)=iterateSource CTS.next c (n+1) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (CTS.next c)

theorem operation (l : w.length≤n) (u : Reach (CTS.initial program w) (n+1)) :
    boundary (row w n) (time w n)=some n ∧
      boundary (row w (n+1)) (time w (n+1))=some (n+1) ∧
      CTS.next (recover (row w n) (time w n))=recover (row w (n+1)) (time w (n+1)) ∧
      Growth.read (row w n)=(recover (row w n) (time w n)).tape.headD false := by
  have h : Reach (CTS.initial program w) n := fun i b => u i (by omega)
  rw [exactState l,exactState (show w.length≤n+1 by omega)]
  refine ⟨?_,?_,following _ _,readHead h (u n (by omega))⟩
  · exact (identify (w:=w) (fun _ _ _ => rfl)).mpr ⟨h,rfl⟩
  exact (identify (w:=w) (fun _ _ _ => rfl)).mpr ⟨u,rfl⟩

theorem injection (a : w.length≤n) (b : v.length≤k) (e : row w n=row v k) : w=v ∧ n=k := by
  obtain ⟨h,d⟩ := unique (afterInput a) (afterInput b) e
  subst v
  exact ⟨rfl,(count w _).symm.trans ((congrArg (rank w) d).trans (count w _))⟩

theorem forever (v : verdict w=true) (n : Nat) : Reach (CTS.initial program w) n := by
  intro j _ h
  exact Bool.false_ne_true (((halts w).mp ⟨j,h⟩).symm.trans v)

theorem limit {p q : Bool} {u v w : Word} (a : Walk p u v q w) :
    w.length≤u.length+3*v.length := by
  induction a with
  | stop => simp
  | @take p b u v q w _ ih =>
    have f : (put p b).length≤4 := by cases b <;> cases p <;> decide
    rw [List.length_append] at ih
    rw [List.length_cons,List.length_cons]
    omega

theorem growing (w : Word) (h : verdict w=true) (m : Nat) :
    ∃n,w.length≤n ∧ boundary (row w n) (time w n)=some n ∧
      m<(recover (row w n) (time w n)).tape.length ∧
      Growth.read (row w n)=(recover (row w n) (time w n)).tape.headD false ∧
      ¬Plate.alarm.eventually (encoding.row w) := by
  obtain ⟨j,l,s,z⟩ := expands w h (m+w.length)
  have b : w.length≤s.length := by
    have d := limit z
    rw [widths,show U.length=4 by rfl] at d
    omega
  obtain ⟨a,_,_,r⟩ := operation b (forever h _)
  refine ⟨s.length,b,a,?_,r,?_⟩
  · rw [exactState b]
    change m<(iterateSource CTS.next (config false w) s.length).tape.length
    rw [z.time,config,widths,show U.length=4 by rfl]
    omega
  intro e
  exact Bool.false_ne_true (((halts w).mp ((correct w).mpr e)).symm.trans h)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Record
