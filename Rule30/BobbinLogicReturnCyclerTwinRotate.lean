import Rule30.BobbinLogicReturnCyclerTwinCarrier

/-! If one unit delays its first effect, rotate the active clock
to the first affected sweep. The five-to-one division law, or its
higher-radix version, survives this change of origin. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false

variable {s t u : Tape} {k : Nat} {p : Digit}

theorem rotate (e : Active k (p::s) u) (j : (send p u).write=p) :
    Active k (s++[p]) (send p u).ones := by
  let v := (send p u).ones
  have step : Sends [p] u [p] v := Sends.row (by
    exact (show ∀z : State, z.write=p → z=⟨p,z.ones⟩ from
      by rintro ⟨q,w⟩ h;dsimp at h;subst q;rfl) _ j)
  have a : Sends [p] (rep u k) [p] (rep v k) := Scale.copies step k
  have b := e.2.1
  have c := e.2.2
  have g : (send p (rep u k)).ones=rep v k := a.2
  rw [act,g,List.cons.injEq] at b
  rw [below,g] at c
  have h : Sends s (rep v k) s u := ⟨b.2,c⟩
  refine ⟨?_,h.thenRun step⟩
  intro d
  rw [Action.extend] at d
  have z := List.append_inj_left d (Action.length _ s)
  apply e.1
  rw [act,j,z]

def Charged (k h : Nat) :=
  ∃s u : Tape,s.length=h ∧ Carrier s ∧ Active k s u ∧ (send 0 u).write≠0

theorem promote (a : Carrier (s++t)) (e : Active k (s++t) u) (b : act u s≠s) :
    Charged k (s++t).length := by
  induction s generalizing t u with
  | nil => exact False.elim (b rfl)
  | cons p s ih =>
    by_cases h : (send 0 u).write=0
    · have d : (send p u).write=p := by
        rw [Action.translate,h];exact (show ∀i : Digit, i+0=i by decide) _
      rw [List.cons_append] at a e
      have r := rotate e d
      have f := a.next
      rw [List.append_assoc] at r f
      have l : act (send p u).ones s≠s := by
        intro q
        exact b (by rw [act,d,q])
      have j := ih f r l
      rw [show ((p::s)++t).length=(s++(t++[p])).length by
        simp only [List.length_append,List.length_cons,List.length_nil];omega]
      exact j
    · exact ⟨_,_,rfl,a,e,h⟩

theorem Active.promote (e : Active k s u) (a : Carrier s) : Charged k s.length := by
  have z : Carrier (s++[]) := by rw [List.append_nil];exact a
  have i : Active k (s++[]) u := by rw [List.append_nil];exact e
  simpa only [List.append_nil] using Cut.promote z i e.1

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut
