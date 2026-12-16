import Rule30.PentaTollEastStrikeGridFifoOrderRead

/-! Head delivery and all-tick reports persist under arbitrary initial
work east from site 8. The edge used to reconstruct the unbounded tape
can then disappear. These physical observations do not require it. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Work
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 700

def Agrees (w : Word) (x : Row) := ∀i,i<8 → x i=encoding.row w i

variable {w : Word} {x : Row} {n k : Nat}

theorem corresponds (h : Agrees w x) : Warm.Matches (job (compile w)) x := by
  unfold Agrees at h
  rw [built] at h
  exact h

theorem same (h : Agrees w x) (t : Nat) :
    Plate.alarm.fires (run x t) ↔ Plate.alarm.fires (run (encoding.row w) t) := by
  rw [built]
  exact Warm.sameAlarm (valid (compile w)) (corresponds h) t

theorem occurrences (h : Agrees w x) (t : Nat) :
    Plate.alarm.fires (run x t) ↔ verdict w=false ∧
      ∃k,(compile w).length≤k ∧ k<(atlas w).size ∧ t=524288*k+69537 := by
  rw [same h,Order.occurrences]

theorem correct (h : Agrees w x) :
    Halts CTS.next CTS.halted (CTS.initial program w) ↔ Plate.alarm.eventually x := by
  rw [Order.correct,Detector.eventually,Detector.eventually]
  exact exists_congr fun t => (same h t).symm

theorem early (h : Agrees w x) (l : k≤(job (compile w)).size) :
    Growth.read (run x (524288*k))=Growth.read (run (encoding.row w) (524288*k)) := by
  rw [built]
  have a := Warm.runs (valid (compile w)) (corresponds h) l
  have b := (valid (compile w)).runs l
  change Growth.read _=Growth.read ((job (compile w)).slot k)
  rw [Growth.read,Growth.read,a.base _ (by decide),b.base _ (by decide),
    a.base _ (by decide),b.base _ (by decide),show (7:Int)=↑(7:Nat) by rfl,
    Stem.sample a _ (by decide),Stem.sample b _ (by decide)]

theorem late (h : Agrees w x) (k : Nat) :
    Growth.read (run x ((job (compile w)).date+7+7*k))=
      Growth.read (run (encoding.row w) ((job (compile w)).date+7+7*k)) := by
  rw [built,run_add,run_add,run_add,run_add,
    alternate (Warm.done (valid (compile w)) (corresponds h)) k,alternate (valid (compile w)).done k]

theorem schedule (d : Nat) (q : Bool) (r : Script) (n : Nat) :
    (∃k,k≤r.length ∧ Record.date d q r n=524288*k) ∨
    (∃j,Record.date d q r n=524288*(r.length+d)+7+7*j) := by
  induction r generalizing q n with
  | nil =>
    rw [Record.date,List.length_nil]
    split
    · exact .inl ⟨0,by decide,rfl⟩
    exact .inr ⟨n-1,by omega⟩
  | cons a r ih =>
    have step (j : Nat) (l : Record.date d q (a::r) n=524288+Record.date d (a.put q) r j) :
        (∃k,k≤(a::r).length ∧ Record.date d q (a::r) n=524288*k) ∨
        (∃i,Record.date d q (a::r) n=524288*((a::r).length+d)+7+7*i) := by
      rw [List.length_cons]
      rcases ih (a.put q) j with ⟨i,u,v⟩|⟨i,v⟩
      · exact .inl ⟨i+1,by omega,by omega⟩
      exact .inr ⟨i,by omega⟩
    by_cases a0 : a.face.valid q=true
    · cases n with
      | zero => exact .inl ⟨0,Nat.zero_le _,by rw [Record.date,if_pos a0,if_pos rfl]⟩
      | succ n => exact step _ (Record.advance a0)
    exact step _ (Record.idle a0)

theorem observed (h : Agrees w x) (n : Nat) :
    Growth.read (run x (Record.time w n))=Growth.read (Record.row w n) := by
  rw [Record.row,Record.time]
  have l := (bound (compile w)).1
  rcases schedule (Record.slack w) false (compile w) n with ⟨k,b,e⟩|⟨k,e⟩
  · rw [e]
    exact early h (by omega)
  have s : (compile w).length+Record.slack w=(job (compile w)).size := by
    unfold Record.slack atlas
    omega
  rw [e,s]
  exact late h k

theorem head (h : Agrees w x) (u : Record.Reach (CTS.initial program w) n)
    (l : ¬CTS.halted (Record.state w n)) :
    Growth.read (run x (Record.time w n))=(Record.state w n).tape.headD false := by
  rw [observed h,Record.readHead u l]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Work
