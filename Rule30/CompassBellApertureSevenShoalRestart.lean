import Rule30.CompassBellApertureSevenShoalPath

/-!
Restart with the actual rim labels, including after a diagnostic
substitution of one data token in the current binary state.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Well (Time Token cells copyTo)
open Tag (Bits)

private theorem add (v : Well.Config (machine control)) (i j : Nat) :
    iterateSource CTS.next v (i+j)=iterateSource CTS.next (iterateSource CTS.next v i) j := by
  induction i generalizing v with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add];exact ih _

variable {t : Time} {s : Row} {d m k : Nat}

theorem Window.restart (u : Window control t s d m) (p : m≤2^k) :
    reaches (raw t s d m k) ↔ (detector control).eventually s := by
  rw [reaches,start,raw,←Tag.Table.initial]
  change Halts CTS.next table.Mark (Stable (machine control) t s d m k) ↔ _
  constructor
  · rintro ⟨i,h⟩
    induction i using Nat.strongRecOn generalizing t s d m k with
    | ind i ih =>
      obtain ⟨n,r,l,a,_,b⟩ := (u.epoch (machine control) p).raw
      by_cases v : i<n
      · exact ⟨0,((b i v).mp h).2⟩
      rw [show i=n+(i-n) by omega,add,a] at h
      have z : m+2≤2^(k+1) := by rw [Nat.pow_succ];have := u.short;omega
      obtain ⟨j,f⟩ := ih (i-n) (by omega) u.advance z h
      exact ⟨1+j,by rw [run_add];exact f⟩
  rintro ⟨i,h⟩
  induction i generalizing t s d m k with
  | zero =>
    obtain ⟨n,r,l,_,_,b⟩ := (u.epoch (machine control) p).raw
    exact ⟨r,(b r l).mpr ⟨rfl,h⟩⟩
  | succ i ih =>
    obtain ⟨n,r,l,a,_,_⟩ := (u.epoch (machine control) p).raw
    have z : m+2≤2^(k+1) := by rw [Nat.pow_succ];have := u.short;omega
    rw [show i+1=1+i by omega,run_add] at h
    obtain ⟨j,g⟩ := ih u.advance z h
    exact ⟨n+j,by rw [add,a];exact g⟩

end Rule30.Watched.Control.Seven.Edge.Shoal
