import Rule30.TrackLyricWestProbeMirror

/-! A finite color wheel driven by the return pulses. These
versions start on a single external bit instead of an absolute
time. Only the proofs refer to the number of ticks since startup. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1500

abbrev Color := Fin 3
def spin (a : Color) (z : Bool) : Color :=
  if z then ⟨(a.val+1)%3,Nat.mod_lt _ (by decide)⟩ else a
def wheel : Nat → Color
  | 0 => 0
  | t+1 => spin (wheel t) (wave (t+1) 0).1

theorem color (t : Nat) : (wheel t).val=t.log2%3 := by
  induction t with
  | zero => simp [wheel]
  | succ t ih =>
    rw [wheel,spin]
    split
    next h =>
      obtain ⟨n,e⟩ := (returns _).mp h
      have d : t.log2=n := by
        rw [Nat.pow_succ] at e
        have := Nat.two_pow_pos n
        exact logarithm _ (by omega) (by omega)
      dsimp only
      rw [ih,d,e,Nat.log2_two_pow]
      omega
    next h =>
      have e := mt (returns _).mpr h
      rw [ih]
      by_cases z : t=0
      · simp [z,show (1:Nat).log2=0 from logarithm _ (by decide) (by decide)]
      have a := (Nat.le_log2 z).mp (Nat.le_refl _)
      have b : t<2^(t.log2+1) := Nat.lt_log2_self
      have u : t+1≠2^(t.log2+1) := fun g => e ⟨_,g⟩
      have r : (t+1).log2=t.log2 := by
        apply logarithm
        · omega
        rw [Nat.pow_succ] at b u
        omega
      rw [r]

def hit (f : Nat → Bool) (s : Nat) := ∀t,f t=true ↔ t=s
def slowWire (f : Nat → Bool) : Nat → Nat → Bool
  | 0,t => f t
  | j+1,t => decide (3≤t) && slowWire f j (t-3)
def drum (f : Nat → Bool) : Nat → Nat → Pair
  | 0,_ => blank
  | t+1,0 => ((decide (0<t) && f (t-1)) || (drum f t 1).2,false)
  | t+1,j+1 =>
    let m := slowWire f (j+1) (t+1)
    let x := (drum f t j).1
    let y := (drum f t (j+2)).2
    (x && !m,y || (x && m))
def dial (f : Nat → Bool) : Nat → Color
  | 0 => 0
  | t+1 => spin (dial f t) (drum f (t+1) 0).1

variable {f : Nat → Bool} {s t : Nat}

theorem delayed (e : hit f s) (t j : Nat) :
    slowWire f j t=true ↔ t=s+3*j := by
  induction j generalizing t with
  | zero => simp [slowWire,e t]
  | succ j ih =>
    rw [slowWire,Bool.and_eq_true,decide_eq_true_eq,ih]
    omega

theorem notYet (e : hit f s) (l : t≤s) (j : Nat) : drum f t j=blank := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    cases j with
    | zero =>
      have g : f (t-1)=false := Bool.eq_false_iff.mpr (mt (e _).mp (by omega))
      rw [drum,g,ih (by omega)]
      simp [blank]
    | succ j =>
      rw [drum,ih (by omega),ih (by omega)]
      rfl

theorem afterHit (e : hit f s) (t j : Nat) : drum f (s+t) j=wave t j := by
  induction t generalizing j with
  | zero => exact notYet e (Nat.le_refl _) _
  | succ t ih =>
    rw [←Nat.add_assoc]
    cases j with
    | zero =>
      have g : (decide (0<s+t) && f (s+t-1))=decide (t=1) := by
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,e]
        omega
      rw [drum,wave,g,ih]
    | succ j =>
      have g : slowWire f (j+1) (s+t+1)=mirror (j+1) (t+1) := by
        apply Bool.eq_iff_iff.mpr
        rw [delayed e,slow]
        omega
      rw [drum,wave,g,ih,ih]

theorem readout (e : hit f s) (t : Nat) : (dial f (s+t)).val=t.log2%3 := by
  have g (j : Nat) (l : j≤s) : dial f j=0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [dial,notYet e l,ih (by omega)];rfl
  have h : dial f (s+t)=wheel t := by
    induction t with
    | zero => exact g s (Nat.le_refl _)
    | succ t ih =>
      rw [←Nat.add_assoc,dial,ih,Nat.add_assoc,afterHit e,wheel]
  rw [h,color]

end Rule30.TrackLyric.West.Probe.Sync.Relay
