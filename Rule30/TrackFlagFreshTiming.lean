import Rule30.TrackFlagFreshReader

/-! Arbitrary ordinary startup, including a startup in the middle
of a marker or packet. Event times below use r+t for the physical
tick and t for the time since the receiver started. -/
namespace Rule30.TrackPairRead.Fresh
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Walk (edge epoch within reaches)
open TrackFlag.Walk.Feed (date)
open TrackFlag.Slate.Shift (strobe)
open Solo (view Stamp finish cursor input)
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {p : CTS.Program} {A : Type}

theorem emptyAt (c : Engine p A) (w : Word) (r : Nat) :
    data c w r (cursor p r)=.wait 0 := by
  have m (e : Nat) (h : e<cursor p r) : date p e≤r := by
    have u : date p e≤finish p e := Nat.le_add_right ..
    by_cases g : e<epoch p r
    · have y := (reaches p e r).mpr g
      have q := Solo.room p e
      omega
    dsimp only [cursor] at h
    split at h
    · have d : e=epoch p r := by omega
      rw [d] at u ⊢
      omega
    omega
  cases y : cursor p r with
  | zero => rfl
  | succ e =>
    have d := m e (by omega)
    have g : ¬heard p w r e := by intro k;have := k.2;omega
    rw [data,receive,if_neg g,silent c w (e:=e) (r:=r) (by omega)]

theorem stored (c : Engine p A) (a : Stamp p) (w : Word) (r t : Nat) :
    let f := fromTick (view p ((Queue.code p).row w)) r
    (state c f t).gate=data c w r (cursor p (r+t)) := by
  dsimp only
  induction t with
  | zero => exact (emptyAt c w r).symm
  | succ t ih =>
    have d := congrArg Prod.fst (localStep c a w r t)
    dsimp only at d
    rw [←Nat.add_assoc,Solo.cursorNext]
    rw [ih] at d
    by_cases g : r+t=finish p (epoch p (r+t))+6
    · rw [if_pos g,Solo.beforeRead p (r+t) g] at d
      rw [if_pos g,data]
      exact d
    rw [if_neg g] at d ⊢
    exact d

theorem atTick (c : Engine p A) (a : Stamp p) (w : Word) (r t : Nat) :
    hit c (fromTick (input (strobe p) ((Queue.code p).row w)) r) t=true ↔
      ∃e,r+t=finish p e+6 ∧ report c w r e=true := by
  have q : input (strobe p)=view p := by funext x j;rw [input,Solo.addressCorrect];rfl
  rw [q]
  have d := congrArg Prod.snd (localStep c a w r t)
  dsimp only at d
  rw [stored c a w r] at d
  by_cases g : r+t=finish p (epoch p (r+t))+6
  · rw [if_pos g,Solo.beforeRead p (r+t) g] at d
    rw [d]
    constructor
    · exact fun h => ⟨_,g,h⟩
    rintro ⟨e,k,f⟩
    rw [k,Solo.appointed]
    exact f
  rw [if_neg g] at d
  rw [d]
  constructor
  · intro h;contradiction
  rintro ⟨e,k,_⟩
  exact False.elim (g (by rw [k,Solo.appointed]))

theorem noExtra (c : Engine p A) (a : Stamp p) (w : Word) (r t : Nat) :
    let f := input (strobe p) ((Queue.code p).row w)
    hit c (fromTick f r) t=true → Solo.hit p f (r+t)=true := by
  dsimp only
  rw [atTick c a,Solo.atTick a]
  rintro ⟨e,k,h⟩
  exact ⟨e,k,sound c h⟩

theorem synchronized (c : Engine p A) (a : Stamp p) (w : Word) (r : Nat) :
    let f := input (strobe p) ((Queue.code p).row w)
    ∃cut,∀t,cut≤t → hit c (fromTick f r) t=Solo.hit p f (r+t) := by
  obtain ⟨e,d⟩ := eventuallyEqual c w r
  refine ⟨edge p (e+1),?_⟩
  intro t l
  apply Bool.eq_iff_iff.mpr
  refine ⟨noExtra c a w r t,?_⟩
  dsimp only
  rw [atTick c a,Solo.atTick a]
  rintro ⟨i,k,h⟩
  have v := (reaches p e (r+t)).mp (by omega)
  rw [k,Solo.appointed] at v
  exact ⟨i,k,(d i (by omega)).trans h⟩

end Rule30.TrackPairRead.Fresh
