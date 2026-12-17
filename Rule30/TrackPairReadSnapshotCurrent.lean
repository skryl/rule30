import Rule30.TrackPairReadSnapshotReader

/-! The current-row theorem used in the short paper. A fixed function
of the trimmed length alone selects either no test or one all-zero
interval at a fixed offset from the right. No repeat-slot arithmetic,
timestamp, untrimmed width or absolute coordinates are supplied. -/
namespace Rule30.TrackPairRead.Snapshot.Width
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackFlag.Walk (date valid wins plan epoch ticket retained)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 2200000

def schedule (p : CTS.Program) (width : Nat) : Option Nat :=
  let s := (width-(Queue.stop p).toNat-3)/2
  if epoch p s%16≠0 then none else
  match select p s with
  | none => none
  | some m => let n := cost .calibrated p m
              if n≤small s then some n else none

def currentRow (p : CTS.Program) (bits : Word) : Bool :=
  match schedule p bits.length with
  | none => false
  | some n => reads (extract p bits) 0 n

theorem budget (p : CTS.Program) (width n : Nat) (h : schedule p width=some n) :
    n≤width.log2.log2 := by
  unfold schedule at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · rename_i g
    obtain rfl := Option.some.inj h
    exact Nat.le_trans g (Short.ascending (Short.ascending (by omega)))
  contradiction

theorem accepts (p : CTS.Program) (bits : Word) :
    currentRow p bits=true ↔ epoch p (virtual p bits)%16=0 ∧ reader p small bits=true := by
  let s := virtual p bits
  by_cases l : epoch p s%16=0
  · cases q : select p s with
    | none =>
      unfold s virtual at l q
      simp [currentRow,schedule,reader,virtual,l,q]
    | some m =>
      by_cases r : cost .calibrated p m≤small s
      · unfold s virtual at l q r
        simp [currentRow,schedule,reader,virtual,l,q,r]
      unfold s virtual at l q r
      simp [currentRow,schedule,reader,virtual,l,q,r]
  unfold s virtual at l
  simp [currentRow,schedule,virtual,l]

theorem ordinary (p : CTS.Program) (h : Word) (cut : Nat)
    (g : (written p h).length≤h.length) :
    ∃e,cut<date p e ∧ valid p e ∧ plan p e=h ∧ e%16=0 := by
  let z := List.replicate cut false++true::h
  let e := Serial.base (panel p) z
  have t : ticket (panel p) e=e := retained _ _
  have y : Serial.label (panel p) e=z := Serial.valid (Serial.room (panel p) z).1
  have k : plan p e=h := by rw [plan,t,y];exact Serial.returns _ _
  have u := (Serial.room (panel p) z).2.2
  have f : height z.length≤Serial.width (panel p) z.length :=
    Nat.le_mul_of_pos_left _ (by unfold Serial.scale;omega)
  have m : cut<height z.length := Nat.lt_of_le_of_lt
    (show cut≤3*z.length by simp [z];omega) Nat.lt_two_pow_self
  refine ⟨e,?_,⟨by rw [t,y],by rwa [k]⟩,k,?_⟩
  · change _≤e at u
    have := TrackFlag.Walk.window p e
    have := TrackFlag.Walk.spacious p e
    omega
  apply Nat.mod_eq_zero_of_dvd
  unfold e Serial.base Serial.width Serial.scale
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.dvd_mul_right ..

theorem reach (p : CTS.Program) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ currentRow p (newest p w t)=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,l,h⟩
    exact (complete p w slower cut).mp ⟨t,l,((accepts ..).mp h).2⟩
  rw [←stopWord]
  rintro ⟨h,b⟩
  change h=w++written p h at b
  have z := congrArg List.length b
  rw [List.length_append] at z
  obtain ⟨n,u⟩ := slower (cost .calibrated p w.length)
  obtain ⟨e,l,a,y,r⟩ := ordinary p h (cut+n+lead p w) (by omega)
  have j : date p e-lead p w+lead p w=date p e := by omega
  refine ⟨date p e-lead p w,by omega,(accepts ..).mpr ⟨?_,?_⟩⟩
  · rwa [clockless,j,current]
  exact (atWidth ..).mpr ⟨e,j,a,by rw [wins,y];exact b,u _ (by omega)⟩

/-- Every positive observation certifies termination. If there is one
then there are observations past every cutoff, also on a cold start. -/
theorem universality (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ currentRow Fixed.source (newest Fixed.source w t)=true) ↔
      Two.CM.Terminates p s :=
  (reach _ _ cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Snapshot.Width
