import Rule30.QuickStopCadenceRepeat

/-! The simulation covers every word through length five.
For every four-bit input, changing site 54 changes only the last
input. This can change the halt verdict or the steady occupancy. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence

open Triplet (Cfg Word before ended)

theorem exact (w : Word) (l : w.length≤5) :
    Halts CTS.next CTS.halted (start w) ↔
      Signal.now.alarm.eventually (encoding.row w) ∧
      ∃ t,reports (encoding.row w) t := by
  have g := sim.correct (load w l)
  have f := (load w l).report
  exact ⟨fun v => ⟨g.mp v,f.mpr v⟩,fun v => f.mp v.2⟩

theorem timing {w : Word} {k : Nat} (l : w.length≤5) (e : ended (start w) k) :
    (∀ t<22*k+32,run (encoding.row w) t 3=idle t) ∧
    (∀ t,reports (encoding.row w) t ↔ t=22*k+32) ∧
    ∀ t,22*k+32≤t → ∃ i,i<34 ∧
      run (encoding.row w) (t+i) 3≠run (encoding.row w) (t+i+11) 3 :=
  (load w l).alarm e

theorem live {w : Word} (l : w.length≤5) (e : ¬Halts CTS.next CTS.halted (start w)) :
    (∀ t,run (encoding.row w) t 3=idle t) ∧ ∀ t,¬reports (encoding.row w) t :=
  (load w l).forever e

theorem selectable (a c : Bool) :
    (∀ i,encoding.row [a,false,c,true] i≠encoding.row [a,false,c,false] i ↔ i=54) ∧
    (∀ d,run (encoding.row [a,false,c,d]) 74 30=d) ∧
    (∀ t<120,run (encoding.row [a,false,c,false]) t 3=idle t) ∧
    (∀ t,reports (encoding.row [a,false,c,false]) t ↔ t=120) ∧
    (∀ t,run (encoding.row [a,false,c,true]) t 3=idle t) ∧
    ∀ t,¬reports (encoding.row [a,false,c,true]) t :=
  ⟨only a false c,fun d => (launched a false c d).2.1,(stop a c).1,(stop a c).2,
   live (by simp) (never (Or.inr rfl) a c)⟩

theorem capacity (a c d : Bool) (k : Nat) :
    let y := contact [a,true,c,d] (4+k)
    y 27=d ∧ head y=decide (k%2=1) ∧ append y=decide (k%2=1) ∧
    tape y=codeword (decide (k%2=1)) d := by
  simpa using retain (b:=true) (d:=d) (Or.inl rfl) a c k

end Rule30.Quick.Stop.Free.Port.Cadence
