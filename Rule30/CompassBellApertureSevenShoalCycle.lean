import Rule30.CompassBellApertureSevenShoalSweep

/-!
No stock is required for visits after a finite prefix is consumed.
Each new 30-tick interval contains a generated one head. If no
future alarm occurs there are infinitely many negative probes.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Tag (Bits)
open Well (Fires)

def Quiet (s : Row) (n : Nat) := ∀ i<n, ¬alarm.fires (run s i)

theorem Quiet.after {s v : Row} {t n : Nat} (z : Quiet s (t+n))
    (e : run s t=v) : Quiet v n := by
  intro i l
  rw [←e,←run_add]
  exact z _ (by omega)

theorem advanceCommand {cs : List Nat} {x n : Nat}
    (z : Quiet (launch cs x) (focus cs+1+n)) :
    run (launch cs x) (focus cs+1+n)=run (launch (rest cs) (act (focus cs) x)) n ∧
    Quiet (launch (rest cs) (act (focus cs) x)) n := by
  have a : x.testBit 0=false :=
    Bool.eq_false_iff.mpr (fun e => z 0 (by omega) ((Control.gate cs x).mpr e))
  have e := (jump cs x a).eq
  exact ⟨by rw [run_add,e],z.after e⟩

def elapsed (cs : List Nat) (j : Nat) := (plan cs).length+10*j

theorem cleared {cs : List Nat} {x j : Nat}
    (z : Quiet (launch cs x) (elapsed cs j)) :
    ∃ y,run (launch cs x) (elapsed cs j)=launch [] y := by
  induction cs generalizing x with
  | cons a cs ih =>
    have e : elapsed (a::cs) j=focus (a::cs)+1+elapsed cs j := by
      simp [elapsed,focus,plan,op];omega
    rw [e] at z ⊢
    obtain ⟨p,q⟩ := advanceCommand z
    rw [p]
    exact ih q
  | nil =>
    induction j generalizing x with
    | zero => exact ⟨x,rfl⟩
    | succ j ih =>
      rw [show elapsed [] (j+1)=focus []+1+(focus [3]+1+elapsed [] j) by
        simp [elapsed,focus,plan];omega] at z ⊢
      obtain ⟨p,q⟩ := advanceCommand z
      obtain ⟨u,v⟩ := advanceCommand (cs:=[3]) (n:=elapsed [] j) q
      rw [p,show rest []=[3] by rfl,u]
      exact ih v

theorem recurring {cs : List Nat} {x j : Nat}
    (z : Quiet (launch cs x) (elapsed cs j)) :
    ∃ t,elapsed cs j≤t ∧ t<elapsed cs j+27 ∧ requestAt (run (launch cs x) t)=true := by
  obtain ⟨y,f⟩ := cleared z
  obtain ⟨i,l,h⟩ := automatic y
  exact ⟨elapsed cs j+i,by omega,by omega,by rw [run_add,f];exact h⟩

theorem Path.forever {v : Bits} {cs : List Nat} {x : Nat} {h r : Nat → Nat}
    (p : Path v (launch cs x) h r) (z : ¬reaches v) (j : Nat) :
    ∃ t,elapsed cs (3*j)≤t ∧ t<elapsed cs (3*j)+27 ∧
      v.length≤r t ∧ h t+(states v (h t)).tape.length≤r t ∧ h t+2^t≤r t ∧
      Fires (machine control) false (states v (r t)) := by
  have n := mt p.correct.mpr z
  obtain ⟨t,l,u,g⟩ := recurring (cs:=cs) (x:=x) (j:=3*j) (fun i _ k => n ⟨i,k⟩)
  obtain ⟨a,b,c,d,_⟩ := p.issue t g
  have e : run (launch cs x) t 1=false := by
    rw [requestAt,Bool.and_eq_true,Bool.not_eq_true'] at g
    exact Bool.eq_false_iff.mpr fun y => n ⟨_,(Watched.alarm_iff _).mpr ⟨g.1,y⟩⟩
  rw [e] at d
  exact ⟨t,l,u,a,b,c,d⟩

end Rule30.Watched.Control.Seven.Edge.Shoal
