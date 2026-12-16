import Rule30.DoubleRelayBobbinTrackQuietTrioCalibrate
import Rule30.DoubleRelayBobbinTrackQuietTrioWords

/-! The first ray tests positions 0,1,2. In the remaining seven
positions there can be at most one high. The last ray covers four
positions chosen at calibration and the middle ray covers the rest. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

def near (k : Nat) := short k 0 2
def mid (k : Nat) := short k 3 (gap k)

def Check (k n : Nat) :=
  profile k 0 2 (near k+n)=false ∧
  profile k 0 (3+gap k) (2^3*mid k+n)=false ∧
  profile k 0 9 (2^5*far k+n)=false

theorem even (k : Nat) {n : Nat} (l : 2^10 ∣ n) : Check k n := by
  refine ⟨?_,?_,?_⟩
  · rw [periodic (Nat.dvd_trans (by decide : 2^(2+1) ∣ 2^10) l)]
    exact (short_ok k 0 2 (.inl rfl)).2.1
  · have d : 2^(3+gap k+1) ∣ n :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (by have := gap_ok k;omega)) l
    rw [periodic d,reduce]
    exact (short_ok k 3 (gap k) (gap_ok k)).2.1
  rw [periodic l,show 9=5+4 by decide,reduce]
  exact (far_ok k).2.1

private theorem lower {k n i t : Nat} (c : Check k n) (p : i<3)
    (v : n=2^i+2^3*t) : False := by
  have h := c.1
  rw [v,←Nat.add_assoc,periodic (Nat.dvd_mul_right (2^3) t)] at h
  obtain ⟨_,_,a,b,d⟩ := short_ok k 0 2 (.inl rfl)
  have u : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases u with rfl|rfl|rfl
  · exact (by decide : true≠false) (a.symm.trans h)
  · exact (by decide : true≠false) (b.symm.trans h)
  exact (by decide : true≠false) (d.symm.trans h)

private theorem upper {k n i t : Nat} (c : Check k n) (p : i<7)
    (v : n=2^3*(2^i+2^7*t)) : False := by
  obtain ⟨_,h,g⟩ := c
  obtain ⟨_,_,a,b,d⟩ := short_ok k 3 (gap k) (gap_ok k)
  obtain ⟨_,_,u,v',_,m⟩ := far_ok k
  have l : 2^(gap k+1) ∣ 2^7*t := Nat.dvd_mul_right_of_dvd
    (Nat.pow_dvd_pow 2 (by have := gap_ok k;omega)) t
  rw [v,←Nat.mul_add,reduce,←Nat.add_assoc,periodic l] at h
  rw [v,Nat.mul_add,←Nat.add_assoc (2^5*far k),←Nat.mul_assoc (2^3) (2^7),
    periodic (by exact Nat.dvd_mul_right (2^10) t : 2^(9+1) ∣ 2^3*2^7*t)] at g
  have z : i=0 ∨ i=1 ∨ ∃j, i=2+j ∧ j<5 := by
    by_cases e : i<2
    · omega
    exact .inr (.inr ⟨i-2,by omega,by omega⟩)
  rcases z with rfl|rfl|⟨j,rfl,jl⟩
  · exact (by decide : true≠false) (a.symm.trans h)
  · exact (by decide : true≠false) (b.symm.trans h)
  change profile k 3 (gap k) (mid k+2^gap k)=true at d
  rw [Nat.pow_add 2 2,←Nat.mul_assoc (2^3),show 2^3*2^2=2^5 by decide,←Nat.mul_add,
    show 9=5+4 by decide,reduce] at g
  have r : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases r with rfl|rfl|rfl|rfl|rfl
  · rcases gap_cover k with ⟨e,_⟩|⟨_,e⟩
    · rw [show (2+0)=gap k by exact e.symm] at h;exact (by decide : true≠false) (d.symm.trans h)
    exact (by decide : true≠false) (e.symm.trans g)
  · exact (by decide : true≠false) (u.symm.trans g)
  · exact (by decide : true≠false) (v'.symm.trans g)
  · rcases gap_cover k with ⟨_,e⟩|⟨e,_⟩
    · exact (by decide : true≠false) (e.symm.trans g)
    rw [show (2+3)=gap k by exact e.symm] at h;exact (by decide : true≠false) (d.symm.trans h)
  exact (by decide : true≠false) (m.symm.trans g)

theorem detect {d : Nat} {u : Word} (g : Spaced d u) (k : Nat) :
    Check k (number u) ↔ 2^10 ∣ number u := by
  refine ⟨fun h => ?_,even k⟩
  rcases front g (show 3≤7 by decide) with ⟨v,e,a,b⟩|⟨i,t,p,r⟩
  · rcases front a (Nat.le_refl 7) with ⟨x,_,_,r⟩|⟨i,t,p,r⟩
    · exact ⟨number x,by rw [b,r,←Nat.mul_assoc]⟩
    exact (upper h p (b.trans (congrArg (2^3*·) r))).elim
  exact (lower h p r).elim

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio
