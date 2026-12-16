import Rule30.QueueDialBranchGuard

/-! The four-cell tag singles out one actual head. All other
paths are rejected on this initial row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Branch
open Vote (Bits)
open Ruler (frame)

variable (v w : Bits)

private theorem all (v : Bits) : v∈Vote.cube := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

private theorem choices (a b : Nat) (q : a%Common.cycle=b) :
    a%Solo.window=b ∨ a%Solo.window=b+Common.cycle := by
  unfold Solo.window
  unfold Common.cycle at *
  omega

theorem gate (t : Nat) (h : guard (frame (Solo.row v) t) w=true) :
    accepts w (Solo.low (frame (Solo.row v) t))=true ↔ t%Common.cycle=date v := by
  have p := checked v
  rw [good,List.all_eq_true] at p
  have b := p w (all w)
  dsimp only at b
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at b
  have g := (visitor v w t).mp h
  rw [Solo.sampleLow,g]
  rcases choices t _ g with k|k
  · rw [k,b.1,beq_iff_eq]
  rw [k,b.2,beq_iff_eq]

theorem select (t : Nat) :
    strobe (frame (Solo.row v) t)=true ↔ t%Common.cycle=date v := by
  simp only [strobe,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨w,_,q,p⟩
    exact (gate v w _ q).mp p
  intro h
  have q := (visitor v v t).mpr (h.trans (self v).symm)
  exact ⟨v,all v,q,(gate v _ _ q).mpr h⟩

theorem raw (t : Nat) (h : strobe (frame (Solo.row v) t)=true) :
    let x := frame (Solo.row v) t
    x 18=(!(if v.c then v.a else v.a ^^ v.b)) ∧ x 24=(v.b ^^ v.c) ∧
    x 34=v.c ∧ x 35=v.c := by
  have q := phaseAt v v t (((select v t).mp h).trans (self v).symm)
  have p := digits v.a v.b v.c
  dsimp only at p
  change residue v.a v.b v.c=_ at q
  rw [q] at p
  have f (i : Nat) (hi : i<58) :
      frame (Solo.row v) t (18+↑i)=(Common.film i).testBit ((Solo.phase v+t)%Common.span) := by
    rw [Solo.rebase _ _ _ (by omega),show Tall.base+(18+↑i-5)=Common.pin+↑i by
        unfold Tall.base;omega,Common.observed _ _ hi]
  exact ⟨(f 0 (by decide)).trans p.1,(f 6 (by decide)).trans p.2.1,
    (f 16 (by decide)).trans p.2.2.1,(f 17 (by decide)).trans p.2.2.2⟩

theorem selected (t : Nat) (h : strobe (frame (Solo.row v) t)=true) :
    result (frame (Solo.row v) t)=v.result := by
  have q := raw v t h
  rw [result,q.1,q.2.1,q.2.2.1]
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem output (t : Nat) : alarm (frame (Solo.row v) t)=true ↔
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
    strobe (frame (Solo.row v) (date v))=true ∧
    ∀t<date v,strobe (frame (Solo.row v) t)=false := by
  have u : date v<Common.cycle := by
    rw [←self,whenEq]
    have := (bound v v).2
    omega
  refine ⟨(select v _).mpr (Nat.mod_eq_of_lt u),?_⟩
  intro t h
  rw [←Bool.not_eq_true,select,Nat.mod_eq_of_lt (by omega : t<Common.cycle)]
  omega

theorem reports :
    (∃t,alarm (frame (Solo.row v) t)=true) ↔ Halts CTS.next CTS.halted (Tri.start v) := by
  constructor
  · rintro ⟨t,q⟩
    exact ((output v t).mp q).2
  intro p
  exact ⟨date v,(output v _).mpr ⟨(select v _).mp (first v).1,p⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Branch
