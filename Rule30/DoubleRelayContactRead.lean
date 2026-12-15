import Rule30.DoubleRelayContactLocate

/-!
Read the full PC, X and Y at every instruction boundary, including
the terminal one. Supply only a bound on two searches. The same
bound works throughout a run and receives no clock parameter.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
open Ruler

def inspect (x : Row) (k : Nat) : Config PC :=
  let v := center x k
  let r := distance x k/512
  let n := reach v k/512
  if v 4 then test r (value true n (low v) (high v))
  else
    let a := !low v
    ⟨if v 20 then .halt else .addY,r,value true n a (high v ^^ a)⟩

variable {x : Row} {r y m k : Nat}

theorem Ready.observe (h : Ready x r m y) (ok : bound r m≤k) :
    inspect (place x r) k=test r y := by
  obtain ⟨e,f⟩ := h.locate ok
  obtain ⟨u,v,b⟩ := h.bits
  rw [inspect,f,e,if_pos h.open.1,h.edge.find k (by unfold bound at ok;omega),u,v,
    show 512*r/512=r by omega,show (512*(2*m)+3)/512=2*m by omega,rebuild b]

theorem Ready.observeExit (h : Ready x r m y) (ok : bound r m≤k) :
    inspect (run (place x r) 2) k=exit r y := by
  obtain ⟨e,f⟩ := h.locateExit ok
  obtain ⟨_,_,z,s,u,v,_⟩ := h.open
  have t : (bit (y/2) ^^ bit y ^^ bit y)=bit (y/2) := by
    cases bit y <;> cases bit (y/2) <;> rfl
  rw [inspect,f,e,z,if_neg (by decide),(h.edge.many 2).find k (by unfold bound at ok;omega),
    s,u,v,Bool.not_not]
  dsimp only
  rw [t,show (512*(2*m)+3+2*2)/512=2*m by omega,rebuild h.bits.2.2]
  simp [exit]

theorem stable {c : Config PC} (h : sim.Rel c x) : ∃ a, ∀ k≥a, inspect x k=c := by
  change Accepted c x at h
  cases h with
  | opening v => exact ⟨_,fun _ ok => v.observe ok⟩
  | middle v => exact ⟨_,fun _ ok => v.observeExit ok⟩

theorem unique {c d : Config PC} (g : sim.Rel c x) (h : sim.Rel d x) : c=d := by
  obtain ⟨a,p⟩ := stable g
  obtain ⟨b,q⟩ := stable h
  exact (p (max a b) (Nat.le_max_left _ _)).symm.trans (q _ (Nat.le_max_right _ _))

theorem Ready.trace (h : Ready x r m y) (i : Nat) (le : i≤r) (ok : bound r m≤k) :
    inspect (run (place x r) (512*i)) k=test (r-i) (y+i) ∧
    inspect (run (place x r) (512*i+2)) k=exit (r-i) (y+i) := by
  have p := h.iter i le
  have t : bound (r-i) (m+i)≤k := by unfold bound at *;omega
  rw [run_add,posted _ _ _ le]
  exact ⟨p.observe t,p.observeExit t⟩

theorem trace (r y i k : Nat) (le : i≤r) (ok : 1024*(r+4*(y/4))+7≤k) :
    inspect (run (seed r y) (512*i)) k=test (r-i) (y+i) ∧
    inspect (run (seed r y) (512*i+2)) k=exit (r-i) (y+i) :=
  (prepared r y).trace i le ok

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
