import Rule30.FlareDockSimulation

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

/-- These are direct word formulas. No source iteration. -/
def initialPart (m j : Nat) : Cfg :=
  let i := j/2
  if j%2=1 then other (true::(pairs (m-(i+1)) ++ (extra true ++ pairs i)))
  else beginAt (pairs (m-i) ++ (extra true ++ pairs i))

def finalPart (k : Nat) : Cfg :=
  if k%2=1 then beginAt (true::pairs (k/2)) else other (pairs (k/2))

def periodicPart (k : Nat) (odd : Bool) : Cfg :=
  if odd then other (true::pairs (k/4-1)) else beginAt (pairs (k/4))

/-- Scan the row for the first mark using Profile. Given this index k,
the current port position suffices to read out the
whole tape and control state, with no absolute command date. -/
def decode (x : Row) (k : Nat) (p : Int) : Cfg :=
  if x (point k) then
    if x p then finalPart k
    else
      let d := (p+265).toNat/286
      initialPart ((k+d)/4) d
  else periodicPart k (phase p)

variable {m j k : Nat}

theorem generatedPart (l : turn m≤j) (h : j≤slot m) :
    state m true j=finalPart (slot m-j) := by
  let i := (j-turn m)/2
  by_cases a : (slot m-j)%2=1
  · rw [finalPart,if_pos a,show (slot m-j)/2=m-(i+1) by
      unfold i;unfold turn slot at *;omega]
    have t : j=turn m+2*i+1 := by unfold i;unfold turn slot at *;omega
    have u : i<m := by unfold turn slot at *;omega
    rw [t,fallingOdd u]
  rw [finalPart,if_neg a,show (slot m-j)/2=m-i by unfold i;unfold turn slot at *;omega]
  have t : j=turn m+2*i := by unfold i;unfold turn slot at *;omega
  have u : i≤m := by unfold turn slot at *;omega
  rw [t,falling u]

theorem priorPart (l : j<turn m) : state m true j=initialPart m j := by
  unfold turn at l
  dsimp only [initialPart]
  by_cases a : j%2=1
  · rw [if_pos a]
    conv => lhs;rw [show j=2*(j/2)+1 by omega]
    exact risingOdd true (by omega)
  rw [if_neg a]
  conv => lhs;rw [show j=2*(j/2) by omega]
  exact rising true (by omega)

theorem regularPart (h : 0<m) (j : Nat) :
    state m false j=periodicPart (slot m) (decide (j%2=1)) := by
  rw [periodicPart,show slot m/4=m by unfold slot;omega]
  by_cases a : j%2=1
  · rw [decide_eq_true a,if_pos rfl,show j=2*(j/2)+1 by omega,next,repeated h,
      show pairs m=false::true::pairs (m-1) by
        simpa [Nat.sub_add_cancel h] using pair (m-1)]
    rfl
  rw [decide_eq_false a,if_neg (by decide),show j=2*(j/2) by omega,repeated h]

theorem complete (h : 0<m) (j : Nat) (v : Bool) (a : v=true → j≤slot m) :
    state m v j=decode (bank m v j) (rank m v j) (port (launch m v) j) := by
  rw [decode,(profile m j v a).value]
  cases v
  · rw [if_neg (by decide),parity];exact regularPart h j
  rw [if_pos rfl,measured m j true a,transit m j true a]
  by_cases u : turn m≤j
  · rw [decide_eq_true u,if_pos (by decide)]
    exact generatedPart u (a rfl)
  rw [decide_eq_false u,if_neg (by decide),outwardAt m j (by omega),
    show (outward j+265).toNat/286=j by unfold outward;omega]
  dsimp only
  rw [show (rank m true j+j)/4=m by have := a rfl;simp only [rank,if_true];unfold slot at *;omega]
  exact priorPart (by omega)

theorem locate {x : Row} {v : Bool} (a : Profile x k v) :
    First (fun r => visit x (point r)=true) k := by
  refine ⟨a.mark,?_⟩
  intro r b p
  exact Bool.noConfusion (p.symm.trans (a.first b))

theorem Track.recover {c : Cfg} {x : Row} {p : Int} (h : Track c x j p) :
    ∃ r, First (fun i => visit x (point i)=true) r ∧
      c=decode x r p := by
  obtain ⟨m,v,u,a,rfl,rfl,rfl⟩ := h
  exact ⟨_,locate (profile m j v a),complete u j v a⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept.Dock
