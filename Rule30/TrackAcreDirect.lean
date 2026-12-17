import Rule30.TrackAcreEdit

/-! All 3m bits placed on the X or Y signal cells survive as
independent information at m later physical commands. The Y
readout uses the actual command and the two retained-X sites.
For X alone the first group uses the adjoining low site. -/
namespace Rule30.TrackAcre
open Stage
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def waitFor (s : Stage) (i : Nat) := clock i-atTick s
def receive (x : Row) (s : Stage) (m i : Nat) : Trio :=
  let t := waitFor s i
  let z := port (count m) i
  (run x t z,run x (t+3) (z+2),run x (t+3) (z+↑(bottom s i)))

theorem latency (s : Stage) (i : Nat) :
    150≤waitFor s i ∧ atTick s+waitFor s i=clock i := by
  have h := (ordered i).1
  unfold waitFor
  cases s <;> simp only [atTick] <;> omega

theorem routed (s : Stage) (m i : Nat) :
    port (count m) i=base s m i+3+↑(waitFor s i) := by
  have e := (time i).1
  have a := clock_date i
  have h := (latency s i).2
  rw [place]
  unfold base lead
  omega

private theorem boundary_cell (x y : Row) (z : Int) (t : Nat)
    (e : run x t (z+t)=run y t (z+t)) (h : ∀j,z<j → x j=y j) :
    x z=y z := by
  have p := Routing.Op.edge x y t (z+t) (fun i l => h i (by omega))
  rw [Int.add_sub_cancel,e,Bool.xor_self] at p
  exact (show ∀a b : Bool,false=(a ^^ b) → a=b by decide) _ _ p

theorem axial (x : Row) (s : Stage) (m : Nat) (f g : Nat → Trio) (i : Nat)
    (l : i<m) (p : ∀j,j<i → f j=g j)
    (h : receive (edit x s m f) s m i=receive (edit x s m g) s m i) : f i=g i := by
  let y := edit x s m f
  let z := edit x s m g
  let b := base s m i
  let c := waitFor s i
  let d := bottom s i
  have u := low s i
  have e := eastern x s m f g i p
  simp only [receive,Prod.mk.injEq,routed s m i] at h
  have a : y (b+3)=z (b+3) := boundary_cell y z _ c h.1 e
  have q : y (b+2)=z (b+2) := by
    apply boundary_cell y z _ (c+3)
    · rw [show b+2+↑(c+3:Nat)=b+3+↑c+2 by omega];exact h.2.1
    intro j l
    by_cases t : j=b+3
    · rw [t];exact a
    exact e j (by unfold b at *;omega)
  have r : y (b+d)=z (b+d) := by
    apply boundary_cell y z _ (c+3)
    · rw [show b+↑d+↑(c+3:Nat)=b+3+↑c+↑d by omega];exact h.2.2
    intro j k
    by_cases t : j=b+3
    · rw [t];exact a
    by_cases v : j=b+2
    · rw [v];exact q
    by_cases w : b+3<j
    · exact e j w
    have m₁ : base s m i≤j := by change b≤j;omega
    have m₂ : j<base s m i+285 := by change j<b+285;omega
    unfold y z
    rw [part _ _ _ _ _ l _ m₁ m₂,part _ _ _ _ _ l _ m₁ m₂,override,override,
      if_neg t,if_neg v,if_neg (by unfold b d at *;omega),if_neg t,if_neg v,
      if_neg (by unfold b d at *;omega)]
  rw [←installed x s m f i l,←installed x s m g i l]
  exact Prod.ext a (Prod.ext q r)

theorem independent (x : Row) (s : Stage) (m : Nat) (f g : Nat → Trio) :
    (∀i,i<m → receive (edit x s m f) s m i=receive (edit x s m g) s m i) →
    ∀i,i<m → f i=g i := by
  intro e i l
  induction i using Nat.strongRecOn with
  | ind i ih => exact axial _ _ _ _ _ _ l (fun j k => ih j k (by omega)) (e i l)

theorem useful_output (u v : Word) (a : Bool) :
    let w := u++a::v
    let p := TrackRibbon.odd (TrackRibbon.burst (basis u))
    let m := u.length+1+v.length
    receive (run (code.row w) 44) Y m u.length=(a,!a && !p,a) := by
  have q := command u v a
  simp only [Prod.mk.injEq,volume] at q
  have t := (latency Y u.length).2
  dsimp only [atTick] at t
  dsimp only [receive,bottom]
  rw [←run_add,←run_add,←Nat.add_assoc,t,Int.natCast_zero,Int.add_zero]
  simp only [Prod.mk.injEq]
  exact ⟨q.1,q.2.2.1,q.2.2.2.1⟩

end Rule30.TrackAcre
