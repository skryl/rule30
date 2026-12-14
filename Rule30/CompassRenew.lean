import Rule30.CompassWake

/-!
The gate writes a count. A second gate reads that count and
restores one. The carrier then passes the next three input cells
through the first gate, at exactly the same sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake
open Ruler
open Motion (Tape Left)
open FiniteDriver (Machine)

variable {x : Row} {w : Tape} {c : Nat}

theorem leads_eq (h : Ready 1 (sample w) x)
    {t : Nat} (le : t≤953) (i : Nat) :
    frame x t (-659-i)=leads w (i+2) t := by
  induction t generalizing i with
  | zero =>
    rw [origin,show (-659:Int)-i= -1-↑(658+i:Nat) by omega,h.2,sample,
      if_neg (by omega),show 658+i-658=i by omega]
  | succ t ih =>
    have prev (j : Nat) : frame x t (-657-j)=leads w j t := by
      match j with
      | 0 => exact (paths h t (by omega)).2
      | 1 => exact (paths h t (by omega)).1
      | j+2 =>
        rw [show (-657:Int)-↑(j+2:Nat)= -659-j by omega]
        exact ih (by omega) j
    rw [add,tick,ih (by omega),show (-659:Int)-i+1= -657-↑(i+1:Nat) by omega,
      show (-659:Int)-i+2= -657-i by omega,prev,prev]
    conv => rhs;rw [leads,Dispatch.makeColumn.step _ _ _ _ (by omega)]
    rw [leads]

theorem receive (h : Ready 1 (sample w) x) :
    Left (run x 953) 295 (arm w) ∧ run x 953 296=signal x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a,b⟩ := cascade h
  refine ⟨?_,b⟩
  intro i
  match i with
  | 0 => exact a
  | n+1 =>
    have e := leads_eq h (t:=953) (Nat.le_refl _) n
    rw [leads,Dispatch.makeColumn.end_at,frame,
        show (-659:Int)-n+↑(953:Nat)=295-↑(n+1:Nat) by omega] at e
    exact e

theorem write (h : Ready 1 (sample w) x) :
    Ready (signal x).toNat w (shift (run x 1791) 147) := by
  obtain ⟨p,r⟩ := receive h
  have e := boot (j:=296) p
  rw [r,resumed,← run_add] at e
  exact e

theorem displaced (x : Row) (t : Nat) (j k : Int) :
    run (shift x j) t k=run x t (k+j) := by
  have v := congrFun (move x j t) (k-t)
  rw [shift,frame,frame,show k-t+t=k by omega,show k-t+j+t=k+j by omega] at v
  exact v

theorem launch (h : Ready c (contact false w) (shift x 147)) :
    Ready 1 w (run x 843) := by
  have r := h.write
  have p : shift (run (shift x 147) 843) (-147)=run x 843 := by
    funext j
    rw [shift,displaced,show j+ -147+147=j by omega]
  rw [p] at r
  exact r

theorem together (h : Ready 1 (sample (contact false w)) x) :
    Ready 1 w (run x 2634) := by
  rw [show 2634=1791+843 by decide,run_add]
  exact launch (write h)

end Rule30.Rotor.Front.Pair.Compass.Port.Wake
