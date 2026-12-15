import Rule30.ForwardLoomMemoryPatch

/-! The promotion and memory diagnostics on the same encoder.
Changing the head prevents the later write while the high data
contact itself is preserved. -/
namespace Rule30.ForwardLoom.Memory
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth tape)
open Valve (join aligned probe headSite)

private def ref := 0x370093e9f4fc78

def promotion (m : Nat) := depth m+12
def gap (m : Nat) := point m-promotion m

def altered (m : Nat) :=
  Copy.flip (run (initial m true) (promotion m)) (headSite (depth m))

theorem ordered (m : Nat) : promotion m+gap m=point m ∧ 0<gap m := by
  dsimp [gap,promotion,point,index,depth]
  omega

theorem injected (m : Nat) :
    altered m=join (run (Rounds.install (8*depth m) ref) 1) (178+208*depth m) := by
  have z := total m
  have p := ordered m
  have q : ∀ s<promotion m, Valve.Clear (run (raw m true) s) (expiry m-s) := by
    intro s hs i hi
    rw [raw,Valve.rail (Valve.start m true) (by decide) _
      (fun j hj => noReport m true j (.inr (by omega))) i hi,Valve.plain]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    dsimp [expiry,point] at *
    omega
  rw [altered,initial,Valve.countdown (by dsimp [expiry];omega) q,
    show expiry m-promotion m=178+208*depth m by dsimp [expiry,promotion];omega,
    raw,promotion,run_add,Relay.arrivalRow,
    show headSite (depth m)=site (8*depth m)+39 by dsimp [headSite,site];omega]
  have swap (x : Row) :
      Copy.flip (join x (178+208*depth m)) (site (8*depth m)+39)=
        join (Copy.flip x (site (8*depth m)+39)) (178+208*depth m) := by
    funext i
    simp only [Copy.flip,join]
    split <;> split <;> first | rfl | dsimp [Valve.ray,site] at *;omega
  rw [swap]
  exact congrArg (fun y => join y (178+208*depth m)) (Relay.predecessor (8*depth m) m)

theorem missed (m : Nat) : ¬probe.eventually (altered m) := by
  rw [injected]
  have h := Rounds.armed (8*depth m) (y:=ref) (by decide)
  have z := (Relay.difference (8*depth m) m).2
  rw [Relay.predecessor] at z
  rw [show 8*depth m=8*depth m-1+1 by dsimp [depth];omega] at h z ⊢
  exact Valve.shifted h (by dsimp [aligned,depth];omega) z (by dsimp [depth];omega)

private theorem background {x : Row} {n : Nat} (h : Armed x (site n)) (hn : 13≤n)
    (t : Nat) (g : ∀ u<t+331, ¬lit (run x u)) (i : Int) (hi : i≤165) :
    run x t i=bit (38-13*↑n+39*↑t+i) := by
  by_cases p : ∀ k≤t/11, ¬release x (site n) k
  · have y := ((h.hold p).prefix (t%11) (by omega)).1
    rw [←run_add,show 11*(t/11)+t%11=t by omega] at y
    rw [y i (by dsimp [site];omega)]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    dsimp [site]
    omega
  have z : ∃ k, k≤t/11 ∧ release x (site n) k := by
    apply Classical.byContradiction
    intro no
    exact p (fun k a r => no ⟨k,a,r⟩)
  obtain ⟨k,c,v⟩ := z
  obtain ⟨q,f⟩ := earliest ⟨_,v⟩
  have a : q≤k := Nat.le_of_not_lt (fun u => f.2 _ u v)
  have rem : t+331≤11*q+flightTime n :=
    Nat.le_of_not_lt (fun u => g _ u (h.report f).1)
  have y := ((h.start f).run (t-11*q)).1
  rw [←run_add,show 11*q+(t-11*q)=t by omega] at y
  rw [y _ (by dsimp [center,site];dsimp [flightTime] at rem;omega)]
  apply Rotor.Front.Pair.Compass.Queue.Flare.same
  dsimp [site,phase,center]
  omega

theorem absent (m : Nat) (t : Nat) (ht : t≤gap m) (i : Int) (a : 0≤i) (b : i≤165) :
    run (altered m) t i=bit (38+39*↑(promotion m+t)+i) := by
  have z := total m
  have p := ordered m
  have h := Rounds.armed (8*depth m) (y:=ref) (by decide)
  have u : ∀ s<1+t+331, ¬lit (run (Rounds.install (8*depth m) ref) s) := by
    intro s hs
    cases s with
    | zero => exact h.1.quiet (by dsimp [site];omega) (by dsimp [site];omega)
    | succ s =>
      rw [Nat.add_comm,run_add]
      have e : run (Rounds.install (8*depth m) ref) 1=Relay.edited (8*depth m) m :=
        (Relay.predecessor _ _).symm
      rw [e]
      exact (Relay.difference _ _).2.2 _ (by dsimp [promotion] at p;omega)
  rw [injected,Valve.above _ _ _ _ (by dsimp [Valve.ray];dsimp [promotion] at p;omega),
    ←run_add,background h (by dsimp [depth];omega) _ u _ b]
  apply Rotor.Front.Pair.Compass.Queue.Flare.same
  dsimp [promotion]
  omega

theorem cascade (m : Nat) :
    let y := run (code.row (tape m true)) (promotion m)
    let a := headSite (depth m)
    let z := Copy.flip y a
    y a=false ∧ run y (gap m-1) 165=true ∧ run y (gap m) 164=true ∧
    run y (gap m) 165=true ∧ run z (gap m-1) 165=false ∧
    run z (gap m) 164=false ∧ run z (gap m) 165=true ∧ ¬probe.eventually z := by
  rw [orbit]
  have o := ordered m
  have a := total m
  have r := indispensable m
  have u := write m true (index m) (by dsimp [index,depth];omega) (by omega)
  simp only [saved,if_pos rfl] at u
  refine ⟨?_,?_,?_,?_,?_,?_,?_,missed m⟩
  · rw [initial,Valve.above _ _ _ _ (by dsimp [Valve.ray,expiry,headSite];omega)]
    exact (Relay.physical m).2
  · rw [←run_add,show promotion m+(gap m-1)=point m-1 by omega]
    exact u.2.2.1
  · rw [←run_add,o.1]
    exact r.2.1
  · rw [←run_add,o.1]
    exact r.2.2.1
  · change run (altered m) (gap m-1) 165=false
    rw [absent _ _ (by omega) _ (by decide) (by decide),
      Rotor.Front.Pair.Compass.Queue.Flare.same (j:=38-39+165) (by dsimp [point] at *;omega)]
    decide
  · change run (altered m) (gap m) 164=false
    rw [absent _ _ (by omega) _ (by decide) (by decide),
      Rotor.Front.Pair.Compass.Queue.Flare.same (j:=38+164) (by dsimp [point] at *;omega)]
    decide
  change run (altered m) (gap m) 165=true
  rw [absent _ _ (by omega) _ (by decide) (by decide),
    Rotor.Front.Pair.Compass.Queue.Flare.same (j:=38+165) (by dsimp [point] at *;omega)]
  decide

end Rule30.ForwardLoom.Memory
