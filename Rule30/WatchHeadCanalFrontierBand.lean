import Rule30.WatchHeadCanalFrontierPhases

/-! A certificate can be entered at any band that covers the initial
fixed strip. One route suffices for all thirteen clock phases. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier

def accepts : Nat → List Band → Bool
  | _, [] => false
  | t, d::ds => valid t d ds

theorem drop {t i : Nat} {ds : List Band} (l : i < ds.length)
    (h : accepts t ds=true) : accepts (t+i) (ds.drop i)=true := by
  induction i generalizing ds t with
  | zero => exact h
  | succ i ih =>
    match ds with
    | [] => simp at l
    | [d] => simp at l
    | d::e::es =>
      rw [accepts,valid,Bool.and_eq_true] at h
      rw [show t+(i+1)=t+1+i by omega,List.drop_succ_cons]
      exact ih (by simp at l; simp; omega) h.2

theorem startHere {ds : List Band} {x : Row} {b : Int} {t : Nat} (a : Lower x b t)
    (h : accepts t ds=true) (f : Holds (ds.headD ⟨0,[]⟩) x b) :
    trace x b t (ds.length-1) := by
  cases ds with
  | nil => contradiction
  | cons d ds => exact sound a f h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem complete : accepts 2 line=true := by decide +kernel

theorem length : line.length=140 := by decide +kernel

def entry (j : Nat) := (line.drop j).headD ⟨0,[]⟩

set_option maxRecDepth 4096 in
theorem covers : ∀ j : Fin 13, (entry j.val).width=41 ∧
    block j.val∈(entry j.val).possible := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem bits : ∀ j : Fin 13, ∀ i : Fin 41,
    (block j.val).testBit i.val=ground (j.val+1) (40-i.val) := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
