import Rule30.WatchHeadSirenInstall

/-! Location and absolute clock of an issued low. Times are in Queue strobes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Plan (Target)
open Siren (target)
theorem later (s : Splice) {n d : Nat} (h : s.row (n+d)=s.row n) : d=0 := by
  apply Classical.byContradiction
  intro e
  have q : 2^d ∣ d := by
    rw [←s.period n d d,s.band,h]
    exact fun _ _ _ => rfl
  exact Nat.not_le.mpr Nat.lt_two_pow_self (Nat.le_of_dvd (by omega) q)

theorem age (s : Splice) {n r : Nat} (h : s.row n=s.row r) : n=r := by
  rcases Nat.le_total n r with e|e
  · have := later (n:=n) (d:=r-n) s (by rw [Nat.add_sub_of_le e,h]);omega
  have := later (n:=r) (d:=n-r) s (by rw [Nat.add_sub_of_le e,h]);omega

theorem ageAt {p : Program} {w : Word} (m : Mount p w) {n j : Nat} {v : Word}
    (h : m.deck.row n=m.panelOf.deck j v) :
    m.deck.E+n=launch j v :=
  age m.panelOf ((aligned m.deck n).trans h)

variable {p : Target} {w : Word} (m : Board p w)

theorem exactAge {i k t : Nat} (a : Issued m i k t) :
    m.deck.E+t=2^k*(body (Siren.Output p (current p w i))/16+1) ∧
    16*m.deck.E≤2^k := by
  obtain ⟨n,j,b,u,l,r,_,ph,h,v,d,rfl,f,rfl⟩ := a
  rw [Mount.move,v,m.panelOf.move m.enabled] at d
  have jv : m.deck.row (n+l)=m.panelOf.deck (j+3) (u++production (target p).prog j b) := by
    rw [m.deck.add,v,d]
    exact m.panelOf.result ..
  have z := m.fresh jv
  dsimp only at z
  constructor
  · have eq := ageAt m jv
    have hr := f.1
    rw [m.uniqueNext f z.1] at hr ⊢
    rw [Siren.Output,h,ph]
    change m.deck.E+(n+l+_)=2^(limit (j+3) u+4)*(body (production (target p).prog j b)/16+1)
    omega
  have bound := (range j (b::u)).2
  have e : limit j (b::u)=limit (j+3) u := by unfold limit;rw [List.length_cons];omega
  rw [e,←ageAt m v] at bound
  rw [Nat.pow_add]
  omega

theorem lowAge {i k t : Nat} (a : Issued m i k t) (b : m.sensor k t=false) :
    m.deck.E+t=2^k*156 ∧ 2495*2^k≤16*t := by
  obtain ⟨y,z⟩ := exactAge m a
  rw [(sense m a).mp b,show body Siren.flag/16+1=156 from rfl] at y
  exact ⟨y,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
