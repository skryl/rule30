import Rule30.DoubleRelayBobbinTrackQuietBlockRead
import Rule30.DoubleRelayBobbinTrackQuietTrio
import Rule30.DoubleRelayBobbinTrackQuietFixed

/-! A snapshot of four simultaneous bits. The address j here is one
more than the command count, while the ray of the first probe has
rank j+2. All calibration is independent of the data. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Block
open TrackBeacon (clock)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def ref (k n r : Nat) := base (k+1) n + 2^(k+1+3*n)*r
def whenAt (k n r : Nat) (s : Hands) := s.elapsed+(ref k n r - 3*2^k)
def Sample (p : CTS.Program) (m : Nat) (x : Row) (k n r : Nat) :=
  let t := whenAt k n r (hands p m x k)
  ∀i,i<n → run x t (clock.tap (k+1+3*i+2)+(t : Int))=false

theorem begins (k n r : Nat) : 4*2^k≤ref k n r := by
  have h := floor (k+1) n
  rw [Nat.pow_succ,Nat.pow_succ] at h
  unfold ref
  omega

theorem later (k n r : Nat) (s : Hands) : date k s≤whenAt k n r s := by
  have := begins k n r
  unfold date whenAt
  omega

theorem rank (p : CTS.Program) (w : Word) (k n r : Nat) :
    age 0 w + whenAt k n r (hands p w.length (board w) k) =
      ref k n r + 2^(k+1)*number (line p w k) := by
  have b := begins k n r
  rw [whenAt,←Nat.add_assoc,(aligned p w k).1,age,Nat.mul_add,
    ←Nat.mul_assoc,Nat.pow_succ]
  omega

theorem observed (p : CTS.Program) (w : Word) (k n r : Nat) :
    Sample p w.length (board w) k n r ↔
      Low (k+1) n (ref k n r+2^(k+1)*number (line p w k)) := by
  rw [←rank,Low]
  unfold pin
  rw [clock.add,show clock.P=1 by rfl,Nat.one_mul]
  rfl

variable {P w : Word}

theorem value (hP : P≠[]) (w : Word) (k n r : Nat) :
    Sample (Shape.table P) (Weave.input w).length (board (Weave.input w)) k n r ↔
      2^(3*n) ∣ number (line (Shape.table P) (Weave.input w) k) := by
  obtain ⟨d,g⟩ := Trio.spacing hP w k
  exact (observed _ _ _ _ _).trans (read (bank _ _ _) g)

private theorem allzero {p : CTS.Program} {x : CTS.Config p}
    (h : ∀i,(iterateSource CTS.next x i).tape.headD false=false) : number x.tape=0 := by
  suffices a : ∀ (w : Word) (q : Fin p.size),
      (∀i,(iterateSource CTS.next (⟨q,w⟩ : CTS.Config p) i).tape.headD false=false) →
      number w=0 from a _ _ h
  intro w
  induction w with
  | nil => intros;rfl
  | cons b w ih =>
    intro q f
    cases b
    · have v := ih (CTS.next (⟨q,false::w⟩ : CTS.Config p)).phase (fun i => f (i+1))
      simp [number,v]
    exact False.elim (Bool.false_ne_true (f 0).symm)

theorem zero (hP : P≠[]) (a : Approaches P w) {k : Nat}
    (g : CTS.halted (iterateSource CTS.next (boundary P w) (k+9))) :
    number (line (Shape.table P) (Weave.input w) k)=0 := by
  apply allzero (x:=iterateSource CTS.next (boundary P w) k)
  intro i
  rw [←Code.plus,←raw]
  exact permanent hP a g _ (by omega)

theorem four (hP : P≠[]) (w : Word) {k : Nat} (l : k%4=2) (r : Nat) :
    Sample (Shape.table P) (Weave.input w).length (board (Weave.input w)) k 4 r ↔
      CTS.halted (iterateSource CTS.next (boundary P w) (k+6)) := by
  rw [value hP]
  constructor
  · exact fun g => Tight.six hP w k l
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 10≤3*4 by decide)) g)
  intro g
  rw [Code.plus] at g
  have len := Nat.le_of_not_gt (fun h => Timing.before_generation
    (iterateSource CTS.next (boundary P w) k) (t:=6) h g)
  obtain ⟨d,f⟩ := Trio.spacing hP w k
  rw [Trio.short_zero f len]
  exact Nat.dvd_zero _

theorem expired {p : CTS.Program} {x : CTS.Config p} {t : Nat} (h : number x.tape=0)
    (l : x.tape.length≤t) : CTS.halted (iterateSource CTS.next x t) := by
  induction t generalizing x with
  | zero => exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero l)
  | succ t ih =>
    rcases x with ⟨q,_|⟨b,u⟩⟩
    · exact Timing.sticky rfl _
    change number (b::u)=0 at h
    change u.length+1≤t+1 at l
    cases b
    · apply ih (x:=CTS.next (⟨q,false::u⟩ : CTS.Config p))
      · change number u=0
        simp [number] at h
        omega
      exact Nat.le_of_succ_le_succ l
    simp [number] at h

theorem five (hP : P≠[]) (a : Approaches P w) (k r : Nat) :
    Sample (Shape.table P) (Weave.input w).length (board (Weave.input w)) k 5 r ↔
      CTS.halted (iterateSource CTS.next (boundary P w) (k+9)) := by
  rw [value hP]
  constructor
  · intro g
    obtain ⟨d,t⟩ := Tight.legal hP w k
    have e := Tight.forced t.1 (r:=3*5) (by omega) g
    have c : (iterateSource CTS.next (boundary P w) k).tape.length≤9 := by
      exact Nat.le_trans (Nat.le_add_left _ _) e.1
    rw [Code.plus]
    exact expired e.2 c
  intro g
  rw [zero hP a g]
  exact Nat.dvd_zero _

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Block
