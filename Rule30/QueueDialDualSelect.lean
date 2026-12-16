import Rule30.QueueDialDualGuard

/-! Both physical guards pulse for all eight inputs. The
single routing site determines which one is used. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dual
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

theorem later (t : Nat) :
    late (frame (Solo.row v) t)=true ↔ t%Common.cycle=date v := by
  rw [late,closed,Bool.or_false]
  simp only [steady,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨w,_,q,p⟩
    exact (gate v w _ q).mp p
  intro h
  have q := (visitor v v t).mpr (h.trans (self v).symm)
  exact ⟨v,all v,q,(gate v _ _ q).mpr h⟩

theorem raw (t : Nat) (h : late (frame (Solo.row v) t)=true) :
    let x := frame (Solo.row v) t
    x 18=(if v.c then v.a else !(v.a ^^ v.b)) ∧ x 24=(v.b ^^ v.c) ∧
    x 34=false ∧ x 35=v.c := by
  have q := phaseAt v v t (((later v t).mp h).trans (self v).symm)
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

theorem route (t : Nat) (h : Solo.strobe (frame (Solo.row v) t)=true) :
    frame (Solo.row v) t 35=v.c := congrArg Bits.c (Solo.selected v t h)

theorem select (t : Nat) :
    strobe (frame (Solo.row v) t)=true ↔ t%Common.cycle=Branch.date v := by
  rw [strobe]
  constructor
  · split
    · intro a
      have r := route v t a
      have p := (Solo.select v t).mp a
      rename_i g
      rw [Branch.date,Branch.bump,←r,g,if_pos rfl,Nat.add_zero,p]
    intro a
    have r := (raw v t a).2.2.2
    have p := (later v t).mp a
    rename_i g
    rw [Branch.date,Branch.bump,←r,if_neg g,p]
    rfl
  intro h
  have r := (Branch.raw v t ((Branch.select v t).mpr h)).2.2.2
  rw [r]
  rw [Branch.date,Branch.bump] at h
  split
  · rename_i g
    rw [if_pos g,Nat.add_zero] at h
    exact (Solo.select v t).mpr h
  rename_i g
  rw [if_neg g] at h
  exact (later v t).mpr h

theorem agrees (t : Nat) :
    alarm (frame (Solo.row v) t)=Branch.alarm (frame (Solo.row v) t) := by
  have p := Bool.eq_iff_iff.mpr ((select v t).trans (Branch.select v t).symm)
  rw [alarm,Branch.alarm,p]
  cases h : Branch.strobe (frame (Solo.row v) t)
  · rfl
  have q := Branch.raw v t h
  rw [result,Branch.result,q.2.2.1,q.2.2.2]
  cases v.c <;> simp

theorem output (t : Nat) : alarm (frame (Solo.row v) t)=true ↔
    t%Common.cycle=Branch.date v ∧ Halts CTS.next CTS.halted (Tri.start v) := by
  rw [agrees,Branch.output]

theorem first :
    strobe (frame (Solo.row v) (Branch.date v))=true ∧
    ∀t<Branch.date v,strobe (frame (Solo.row v) t)=false := by
  have p (t : Nat) := Bool.eq_iff_iff.mpr ((select v t).trans (Branch.select v t).symm)
  simp only [p]
  exact Branch.first v

theorem reports :
    (∃t,alarm (frame (Solo.row v) t)=true) ↔ Halts CTS.next CTS.halted (Tri.start v) := by
  simp only [agrees]
  exact Branch.reports v

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dual
