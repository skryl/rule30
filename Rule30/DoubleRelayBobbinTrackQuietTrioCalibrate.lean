import Rule30.DoubleRelayBobbinTrackQuietTrioShift

/-! Calibration uses the same pair of adjacent live cells as the
command reader. The three shifts and three ray indices depend only
on the command number. No input bit enters a calibration. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

def profile (k b d i : Nat) : Bool :=
  clock.row (2^(k+1+b)*i) (clock.tap (k+1+b+d))

theorem flip (k b d : Nat) : Flip (profile k b d) (2^d) := by
  intro i
  rw [profile,profile,Nat.mul_add,←Nat.pow_add]
  exact Bool.eq_not_of_ne (clock.front _ _).1

theorem reduce (k b d i : Nat) :
    profile k 0 (b+d) (2^b*i)=profile k b d i := by
  rw [profile,profile,Nat.pow_add 2 (k+1) b,Nat.mul_assoc,←Nat.add_assoc]

theorem periodic {k b d m i : Nat} (h : 2^(d+1) ∣ m) :
    profile k b d (i+m)=profile k b d i := by
  obtain ⟨t,rfl⟩ := h
  rw [profile,profile,Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add,←Nat.add_assoc]
  exact clock.periodic _ _ _ _ (clock.decreasing (Nat.lt_succ_self _))

private def first (m : Nat) (p : Nat → Bool) := ((List.range m).find? p).getD 0

private theorem picked {m : Nat} {p : Nat → Bool} (h : ∃i,i<m ∧ p i=true) :
    first m p<m ∧ p (first m p)=true := by
  obtain ⟨i,e,g⟩ := h
  obtain ⟨j,v⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨i,List.mem_range.mpr e,g⟩ : ((List.range m).find? p).isSome=true)
  rw [first,v]
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some v),List.find?_some v⟩

private def test (f : Nat → Bool) (i : Nat) :=
  decide (f i=false ∧ f (i+1)=true ∧ f (i+2)=true)

def short (k b d : Nat) := first 96 (test (profile k b d))

theorem short_ok (k b d : Nat) (e : d=2 ∨ d=5) :
    let f := profile k b d
    let i := short k b d
    i<96 ∧ f i=false ∧ f (i+1)=true ∧ f (i+2)=true ∧ f (i+2^d)=true := by
  have z : ∃n, 2^d=2*n ∧ n≤16 := by
    rcases e with rfl|rfl
    · exact ⟨2,rfl,by decide⟩
    exact ⟨16,rfl,by decide⟩
  obtain ⟨n,u,v⟩ := z
  have h := flip k b d
  rw [u] at h
  obtain ⟨j,l,a⟩ := consecutive h
  have b' := picked (m:=96) (p:=test (profile k b d))
    ⟨j,by omega,decide_eq_true a⟩
  rw [test,decide_eq_true_eq] at b'
  refine ⟨b'.1,b'.2.1,b'.2.2.1,b'.2.2.2,?_⟩
  dsimp only [short]
  rw [flip _ _ _,b'.2.1]
  rfl

private def wide (f : Nat → Bool) (i : Nat) :=
  decide (f i=false ∧ f (i+2)=true ∧ f (i+4)=true ∧ (f (i+8)=true ∨ f (i+1)=true))

def far (k : Nat) := first 80 (wide (profile k 5 4))

theorem far_ok (k : Nat) :
    let f := profile k 5 4
    let i := far k
    i<80 ∧ f i=false ∧ f (i+2)=true ∧ f (i+4)=true ∧
      (f (i+8)=true ∨ f (i+1)=true) ∧ f (i+16)=true := by
  obtain ⟨j,l,a⟩ := across (flip k 5 4)
  have h := picked (m:=80) (p:=wide (profile k 5 4)) ⟨j,l,decide_eq_true a⟩
  rw [wide,decide_eq_true_eq] at h
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_⟩
  dsimp only [far]
  rw [show 16=2^4 by rfl,flip _ _ _,h.2.1]
  rfl

def gap (k : Nat) := if profile k 5 4 (far k+8) then 2 else 5

theorem gap_ok (k : Nat) : gap k=2 ∨ gap k=5 := by unfold gap;split <;> simp

theorem gap_cover (k : Nat) :
    (gap k=2 ∧ profile k 5 4 (far k+8)=true) ∨
      (gap k=5 ∧ profile k 5 4 (far k+1)=true) := by
  by_cases e : profile k 5 4 (far k+8)=true
  · exact .inl ⟨by simp [gap,e],e⟩
  exact .inr ⟨by simp [gap,e],(far_ok k).2.2.2.2.1.resolve_left e⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio
