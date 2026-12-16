import Rule30.CompassQueueFlareResendWindow

/-! The first data low after opening must break the heartbeat.
This conditional theorem applies to every resting input row.
The concrete one-bit source supplies the required low. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

open Port (Rest doubleLow firstDouble)

variable {x : Row} {j n k t : Nat}

theorem eventually (h : Rest x (site n)) (g : opened x (site n) j)
    (e : ∀ i<j,¬doubleLow x (site n) i) :
    Column.detects x ↔ ∃ i≥j,data x (site n) i := by
  rw [Column.equivalence h.ready.armed,h.exact]
  constructor
  · rintro ⟨i,b⟩
    exact ⟨i,Nat.le_of_not_lt (fun p => e i p b),b.2⟩
  rintro ⟨i,l,d⟩
  apply Classical.byContradiction
  intro p
  exact p ⟨i,stays h g l (fun u _ m => p ⟨u,m⟩),d⟩

theorem nextLow (h : Rest x (site n)) (g : opened x (site n) j)
    (e : ∀ i<j,¬doubleLow x (site n) i) (l : j≤k) (d : data x (site n) k)
    (p : ∀ i,j≤i → i<k → ¬data x (site n) i) :
    Column.Heartbeat.breaks x (11*k+39+26*n) := by
  rw [Column.Heartbeat.first_miss h.ready.armed,h.time]
  exact ⟨k,guaranteed h g e l d p,by omega⟩

theorem latched (n : Nat) : opened (board n true) (site n) 2 ∧
    ∀ i<2,¬doubleLow (board n true) (site n) i :=
  ⟨(ordinary n 2 (by decide)).2.1,fun i l => (low n).2 i (by omega)⟩

theorem noData (n : Nat) (j : Nat) : ¬data (board n false) (site n) j := by
  have e := Rounds.closes (ready n false) (top n false) (by decide +kernel)
  have v := (Rounds.persist e (11*j)).2
  rw [←run_add,show 9+11*j=11*j+9 by omega,
    show (10+11*j)%11=10 by omega] at v
  have c : ∀ i : Fin 512,(shield 10).testBit i.val=true → i.val.testBit 0=true :=
    by decide +kernel
  have s := c ⟨word (run (board n false) (11*j+9)) (gate (n+1)) 9,short ..⟩ v
  dsimp only at s
  rw [word_bit _ _ (by decide),show gate (n+1)+↑(0:Nat)=site n+10 by unfold gate site;omega] at s
  unfold data
  rw [s]
  decide

theorem noArrival (n : Nat) (t : Nat) :
    ¬arrival (run (board n false) t) (site n) := by
  have z : ∀ i<t/11,¬doubleLow (board n false) (site n) i :=
    fun i _ p => noData n i p.2
  rintro ⟨p,s⟩
  have l := ((rest n false).phase z).mp p
  apply noData n (t/11)
  rw [data,show 11*(t/11)+9=t by omega]
  exact s

theorem result (n : Nat) (b : Bool) (i : Nat) :
    ((clock n b).RawReport [1] 0 i 0 ↔ Column.detects (board n b)) ∧
    (Column.Heartbeat.intact (board n b) ↔ b=false) := by
  have r : rings (board n b) ↔ b=true := by
    cases b
    · exact iff_of_false (silent n) (by decide)
    exact iff_of_true (spatial n).rings rfl
  rw [report,Column.Heartbeat.exact_clock (ready n b),Column.equivalence (ready n b),r]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend
