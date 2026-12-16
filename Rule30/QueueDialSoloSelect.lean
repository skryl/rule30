import Rule30.QueueDialSoloTime

/-! The four-cell tag singles out one actual launch. All other
paths are rejected on this initial row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
open Vote (Bits)
open Ruler (frame)

variable (v w : Bits)

private theorem all (v : Bits) : v∈Vote.cube := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem sampleLow (t : Nat) : low (frame (row v) t)=sample (code v) (t%window) := by
  have q := checked v
  rw [good,Bool.and_eq_true,Bool.and_eq_true,checkEq,List.all_eq_true] at q
  have p (i : Nat) (h : i<4) :
      frame (row v) t (1+↑i)=
      (build (code v) (75-i)).x.testBit ((t%window)%(build (code v) (75-i)).P) := by
    have g : (build (code v) (75-i)).P∣window :=
      Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (q.1.2 i (List.mem_range.mpr h)))
    rw [Nat.mod_mod_of_dvd t g,buildEq]
    exact Roll.read (installed v) (width v).1 q.1.1 t i (by omega)
  simp only [low,sample,pack,p 0 (by decide),p 1 (by decide),p 2 (by decide),p 3 (by decide)]

private theorem choices (a b : Nat) (q : a%Common.cycle=b) :
    a%window=b ∨ a%window=b+Common.cycle := by
  unfold window
  unfold Common.cycle at *
  omega

theorem gate (t : Nat) (h : guard (frame (row v) t) w=true) :
    accepts w (low (frame (row v) t))=true ↔ t%Common.cycle=date v := by
  have p := checked v
  rw [good,Bool.and_eq_true,List.all_eq_true] at p
  have b := p.2 w (all w)
  dsimp only at b
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at b
  have g := (visitor v w t).mp h
  rw [sampleLow,g]
  rcases choices t _ g with k|k
  · rw [k,b.1,beq_iff_eq]
  rw [k,b.2,beq_iff_eq]

theorem select (t : Nat) :
    strobe (frame (row v) t)=true ↔ t%Common.cycle=date v := by
  simp only [strobe,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨w,_,q,p⟩
    exact (gate v w _ q).mp p
  intro h
  have q := (visitor v v t).mpr (h.trans (self v).symm)
  exact ⟨v,all v,q,(gate v _ _ q).mpr h⟩

theorem selected (t : Nat) (h : strobe (frame (row v) t)=true) :
    read (frame (row v) t)=v :=
  visitValue v v t (((select v t).mp h).trans (self v).symm)

theorem output (t : Nat) : alarm (frame (row v) t)=true ↔
    t%Common.cycle=date v ∧ Halts CTS.next CTS.halted (Tri.start v) := by
  rw [alarm,Bool.and_eq_true,Tri.verdict]
  constructor
  · rintro ⟨q,p⟩
    rw [selected v t q] at p
    exact ⟨(select v t).mp q,p⟩
  rintro ⟨g,p⟩
  have q := (select v t).mpr g
  exact ⟨q,by rw [selected v t q,p]⟩

theorem first :
    strobe (frame (row v) (date v))=true ∧
    ∀t<date v,strobe (frame (row v) t)=false := by
  have u : date v<Common.cycle := by rw [←self];exact (bound v v).2
  refine ⟨(select v _).mpr (Nat.mod_eq_of_lt u),?_⟩
  intro t h
  rw [←Bool.not_eq_true,select,Nat.mod_eq_of_lt (by omega : t<Common.cycle)]
  omega

theorem reports :
    (∃t,alarm (frame (row v) t)=true) ↔ Halts CTS.next CTS.halted (Tri.start v) := by
  constructor
  · rintro ⟨t,q⟩
    exact ((output v t).mp q).2
  intro p
  exact ⟨date v,(output v _).mpr ⟨(select v _).mp (first v).1,p⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
