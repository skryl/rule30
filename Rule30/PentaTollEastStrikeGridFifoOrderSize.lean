import Rule30.PentaTollEastStrikeGridFifoOrder

/-! Linear installation bound. Every live input reaches the mixed
alternating regime and doubles indefinitely. The time of an actual
halt has an explicit linear upper bound in this family. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 700

theorem width (p : Bool) (w : Word) : (out p w).length≤4*w.length := by
  induction w generalizing p with
  | nil => exact Nat.le_refl _
  | cons b v ih =>
    have l : (put p b).length≤4 := by cases p <;> cases b <;> decide
    rw [out,List.length_append,List.length_cons]
    have := ih (!p)
    omega

theorem middleBound (a : Bool) : (middlePass a).length≤8 := by cases a <;> decide +kernel

theorem tailBound (a c : Bool) (g : Word) :
    (lastPass a c g).length≤5*g.length+13 := by
  have z : (out true (out a U)).length≤12 := by cases a <;> decide +kernel
  have h := width true g
  cases c <;> simp only [lastPass,fixed,gated,erase,List.length_map,List.length_append,List.length_cons,
    List.length_nil,Bool.false_eq_true,if_false,if_true] <;> omega

theorem budget (w : Word) : (compile w).length≤85*w.length := by
  cases w with
  | nil => exact Nat.le_refl _
  | cons b v =>
    let a := turn true v
    let f := out true v
    let c := turn a f
    let g := out a f
    have l : (frontPass b v).length=1+v.length+4+f.length := by
      simp [frontPass,gated,fixed,U,f] <;> omega
    have t : f.length≤4*v.length := width _ _
    have e : g.length≤4*f.length := width _ _
    have := middleBound a
    have := tailBound a c g
    rw [show compile (b::v)=frontPass b v++middlePass a++lastPass a c g by rfl,
      List.length_append,List.length_append,List.length_cons,l]
    omega

theorem patch (w : Word) :
    (encoding.data w).length≤34603008*(85*w.length+7)+824 := by
  simp only [encoding,Spool.code,Anchor.encode,List.length_ofFn]
  unfold Anchor.cut HiddenTile.Siren.base Spool.Job.date atlas
  have := bound (compile w)
  have := budget w
  omega

theorem latest (w : Word) (t : Nat) (h : Plate.alarm.fires (run (encoding.row w) t)) :
    t<524288*(85*w.length+7) := by
  obtain ⟨_,k,_,s,l⟩ := (occurrences w t).mp h
  unfold atlas at s
  have := bound (compile w)
  have := budget w
  omega

theorem Walk.time {p q : Bool} {v w t : Word} (h : Walk p v t q w) :
    iterateSource CTS.next (config p v) t.length=config q w := by
  induction h with
  | stop => rfl
  | take _ ih => rw [List.length_cons,iterateSource,one,ih]

theorem finite (w : Word) (h : Halts CTS.next CTS.halted (CTS.initial program w)) :
    ∃n,n≤85*w.length ∧ CTS.halted (iterateSource CTS.next (CTS.initial program w) n) := by
  have e := (dead w).mp ((halts w).mp h)
  have u : ∀q : Bool,∀r : Script,(symbols q r).length≤r.length := by
    intro q r
    induction r generalizing q with
    | nil => exact Nat.le_refl _
    | cons a r ih =>
      have := ih (a.put q)
      rw [symbols,List.length_cons]
      split <;> (try rw [List.length_cons]) <;> omega
  refine ⟨(transcript w).length,?_,?_⟩
  · rw [←(compiled w).1]
    exact Nat.le_trans (u _ _) (budget _)
  change CTS.halted (iterateSource CTS.next (config false w) _)
  rw [(pathToEnd w).time,e]
  rfl

theorem expands (w : Word) (v : verdict w=true) (n : Nat) :
    ∃k,n<k ∧ ∃s, Walk false w s false (copies U k) := by
  induction n with
  | zero =>
    obtain ⟨a,k,l,b⟩ := active w v
    have h := pathToEnd w
    rw [a,b] at h
    exact ⟨k,l,_,h⟩
  | succ n ih =>
    obtain ⟨k,l,s,h⟩ := ih
    exact ⟨2*k,by omega,_,compose h (grow k)⟩

theorem unbounded (w : Word) (v : verdict w=true) (n : Nat) :
    ∃k t,n<(iterateSource CTS.next (CTS.initial program w) k).tape.length ∧
      Journey (iterateSource CTS.next (CTS.initial program w) k) (run (encoding.row w) t) ∧
      Growth.read (run (encoding.row w) t)=true ∧ ¬Plate.alarm.eventually (encoding.row w) := by
  obtain ⟨j,l,s,z⟩ := expands w v n
  have no : ¬Halts CTS.next CTS.halted (CTS.initial program w) := by rw [halts,v];decide
  obtain ⟨t,_,_,h⟩ := visited (initialized w) s.length (fun i _ p => no ⟨i,p⟩)
  refine ⟨s.length,t,?_,h,?_,fun e => no ((correct w).mpr e)⟩
  · change n<(iterateSource CTS.next (config false w) _).tape.length
    rw [z.time,config,widths,show U.length=4 by rfl]
    omega
  rw [head h (fun e => no ⟨_,e⟩)]
  change (iterateSource CTS.next (config false w) _).tape.headD false=true
  rw [z.time,show j=j-1+1 by omega,copies]
  rfl

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
