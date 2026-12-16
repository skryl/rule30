import Rule30.FlareDockBank

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

def step (x : Row) (p : Int) : Int := if visit x p then p-286 else p+286
def port (x : Row) : Nat → Int
  | 0 => -265
  | j+1 => step (run x (tickAt j)) (port x j)

def phase (p : Int) := decide (p%572=21)

theorem parity (x : Row) (j : Nat) : phase (port x j)=decide (j%2=1) := by
  have z : port x j%572=if j%2=1 then 21 else 307 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [port,step]
      split <;> split at * <;> omega
  rw [phase,z]
  split <;> rename_i h <;> simp [h]

variable (m j : Nat)

def berth (m j : Nat) :=
  if j≤slot m then j else slot m+1-j%2

theorem docked : port (launch m false) j=outward (berth m j) := by
  induction j with
  | zero => rw [berth,if_pos (Nat.zero_le _)];rfl
  | succ j ih =>
    rw [port,ih]
    change step (bank m false j) _=_
    by_cases l : berth m j≤slot m
    · obtain ⟨a,b⟩ := (quietProfile m j).before _ l
      rw [step,visit,a,b,if_neg (by decide)]
      have e : berth m (j+1)=berth m j+1 := by
        by_cases u : j≤slot m <;> by_cases v : j+1≤slot m <;>
          simp [berth,u,v] at l ⊢ <;> unfold slot at * <;> omega
      rw [e]
      unfold outward;omega
    have e : berth m j=slot m+1 ∧ berth m (j+1)=slot m := by
      by_cases u : j≤slot m <;> by_cases v : j+1≤slot m <;>
          simp [berth,u,v] at l ⊢ <;> unfold slot at * <;> omega
    rw [e.1,e.2,offset,step,(quietProfile m j).mark,if_pos rfl]
    unfold outward point base;omega

theorem outwardAt (l : j≤turn m) : port (launch m true) j=outward j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [port,ih (by omega)]
    change step (bank m true j) _=_
    unfold turn at l
    have u := (pulseProfile (j:=j) (m:=m) (by unfold slot;omega)).before j (by unfold slot;omega)
    rw [step,visit,u.1,u.2,if_neg (by decide)]
    unfold outward;omega

theorem returnAt (l : turn m≤j) (u : j≤slot m) :
    port (launch m true) j=point (slot m-j) := by
  induction j with
  | zero => unfold turn at l;omega
  | succ j ih =>
    by_cases e : j+1=turn m
    · rw [outwardAt _ _ (by omega)]
      unfold turn at e
      unfold outward point base slot;omega
    rw [port,ih (by omega) (by omega),step,visit,(packetAt m j (by omega)).2,Bool.true_or,if_pos rfl]
    unfold point base;omega

theorem measured (v : Bool) (h : v=true → j≤slot m) :
    bank m v j (port (launch m v) j)=sample (seed m v) j := by
  rw [transit m j v h]
  cases v
  · rw [docked]
    by_cases l : berth m j≤slot m
    · rw [((quietProfile m j).before _ l).1];rfl
    have e : berth m j=slot m+1 := by
      by_cases u : j≤slot m <;> simp [berth,u] at l ⊢ <;> omega
    rw [e,offset,(quietProfile m j).value];rfl
  by_cases e : turn m≤j
  · rw [returnAt m j e (h rfl),(pulseProfile (h rfl)).value,decide_eq_true e];rfl
  rw [outwardAt m j (by omega),
    ((pulseProfile (h rfl)).before j (by unfold turn at e;unfold slot;omega)).1,
    decide_eq_false e];rfl

theorem everyHead (u : 0<m) (v : Bool) (l : v=true → j<slot m) :
    (state m v j).tape.head?=
      some (phase (port (launch m v) j) ^^ bank m v j (port (launch m v) j)) := by
  rw [parity,measured m j v (fun e => Nat.le_of_lt (l e))]
  exact heads u v j l

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
