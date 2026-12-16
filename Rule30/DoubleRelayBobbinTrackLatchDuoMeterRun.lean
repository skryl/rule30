import Rule30.DoubleRelayBobbinTrackLatchDuoMeterPhase

/-! The same finite reader can be opened at any time without phase
information. Every report comes from a fresh raw mismatch. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Meter
open Rotor.Front.Pair.Compass.Queue.Flare
open Rule30.ForwardLoom.Echo (reading)
set_option Elab.async false

variable {x : Row} {n L : Nat}

private theorem recover (x : Row) (t k : Nat)
    (h : ∀i,k≤i → i≤k+3 → ¬mismatch x t i) :
    reading x 6 (t+5+k)=model (sync x t+5+k) := by
  have f (i : Nat) (a : k≤i) (b : i≤k+3) :
      OK x (sync x t+5+i) (t+5+i) := Classical.byContradiction (h i a b)
  apply determined (f k (by omega) (by omega))
  · rw [Nat.add_assoc,Nat.add_assoc (t+5)]
    exact f _ (by omega) (by omega)
  · rw [Nat.add_assoc,Nat.add_assoc (t+5)]
    exact f _ (by omega) (by omega)
  rw [Nat.add_assoc,Nat.add_assoc (t+5)]
  exact f _ (by omega) (by omega)

private theorem witness {x : Row} {t k : Nat}
    (g : reading x 6 (t+5+k) ≠ reading x 6 (t+5+k+11)) :
    ∃i,k≤i ∧ i≤k+14 ∧ mismatch x t i := by
  apply Classical.byContradiction
  intro z
  have f (j : Nat) (a : k≤j) (b : j≤k+11) :=
    recover x t j (fun i l r w => z ⟨i,by omega,by omega,w⟩)
  apply g
  rw [f k (by omega) (by omega),Nat.add_assoc (t+5) k 11,
    f (k+11) (by omega) (by omega),←Nat.add_assoc,cycle]

theorem recurring (h : Armed x (site n)) (t cut : Nat) :
    (∃i,cut≤i ∧ mismatch x t i) ↔ rings x := by
  constructor
  · rintro ⟨i,_,p⟩
    exact Classical.byContradiction (fun r=>silence h r _ _ p)
  intro r
  obtain ⟨k,p⟩ := (Rule30.ForwardLoom.Echo.restart h
    (show (6:Int)+1<site n by unfold site;omega) (t+5+cut)).mpr r
  rw [Nat.add_assoc (t+5) cut k] at p
  obtain ⟨i,l,_,z⟩ := witness p
  exact ⟨i,by omega,z⟩

theorem bound (h : Armed x (site n)) (e : first x (L+2)) (t cut : Nat) :
    let u := t+5+cut+11
    ∃i,cut≤i ∧ mismatch x t i ∧ 2*(i-cut)≤
      (if L≤u then u-L+115 else 2*(L-u)+40) := by
  let u := t+5+cut+11
  let m := (u-L+25)/26
  have v : u≤L+26*m := by unfold m;omega
  obtain ⟨k,_,a,p⟩ := Rule30.ForwardLoom.Echo.gap h e (m:=m)
    (show t+5+cut<u by unfold u;omega)
    (j:=L+26*m-u) (Nat.add_sub_of_le v) (i:=6) (d:=13*m+5) (by omega)
  rw [Nat.add_assoc (t+5) cut k,show u+k=t+5+(cut+k)+11 by unfold u;omega] at p
  obtain ⟨i,l,g,z⟩ := witness p
  refine ⟨i,by omega,z,?_⟩
  dsimp only
  unfold m u at *
  split <;> omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Meter
