import Rule30.WatchHeadCanalAge

/-! For a fixed table, a nonempty previous append forces the input
length too. A live generated candidate therefore cannot compete
with any other input at the same natural clock time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age
open Compass.Pulse (Word)
open CTS (Program)

def current (p : Program) (w : Word) (k : Nat) :=
  (iterateSource CTS.next (CTS.initial p w) k).tape

def edge (p : Program) (w : Word) (k u : Nat) :=
  launch 0 w+u=launch (3*k) (current p w k)

variable {p : Program} {w x : Word} {k l u : Nat}

theorem reading (p : Program) (w : Word) (a : k≤w.length) :
    current p w k=w.drop k++Latch.Scan.emitted p 0 (w.take k) := by
  have h := Latch.Scan.reached p 0 (w.take k) (w.drop k)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left a,Latch.Scan.start] at h
  exact congrArg CTS.Config.tape h

theorem output (h : edge p w k u) (g : edge p x k u)
    (a : k≤w.length) (b : k≤x.length) :
    2^(3*(w.drop k).length)*body (Latch.Scan.emitted p 0 (w.take k))=
    2^(3*(x.drop k).length)*body (Latch.Scan.emitted p 0 (w.take k)) := by
  have t := balance h g
  rw [reading p w a,reading p x b,Queue.append,Queue.append,
    ←consumed h g (Nat.le_refl _)] at t
  omega

theorem fixedLength (h : edge p w k u) (g : edge p x k u)
    (q : Latch.Scan.emitted p 0 (w.take k)≠[]) : w.length=x.length := by
  have t := congrArg List.length (consumed h g (Nat.le_refl _))
  rw [List.length_take,List.length_take] at t
  by_cases a : k≤w.length
  · have b : k≤x.length := by omega
    have s : 0<body (Latch.Scan.emitted p 0 (w.take k)) :=
      Nat.pos_of_ne_zero fun f => q (injective f)
    have e := Nat.mul_right_cancel s (output h g a b)
    have i := (Nat.pow_le_pow_iff_right (by decide : 1<(2:Nat))).mp (Nat.le_of_eq e)
    have j := (Nat.pow_le_pow_iff_right (by decide : 1<(2:Nat))).mp (Nat.le_of_eq e.symm)
    rw [List.length_drop,List.length_drop] at i j
    omega
  omega

theorem forcedInput (h : edge p w k u) (g : edge p x l u)
    (a : w.length≤k) (q : current p w k≠[]) : k=l ∧ w=x := by
  obtain ⟨rfl,t⟩ := rigid h g
  refine ⟨rfl,?_⟩
  have b : x.length≤k := by
    by_cases z : k≤w.length
    · rw [reading _ _ z,List.drop_eq_nil_of_le a,List.nil_append] at q
      have e := fixedLength h g q
      omega
    have e := congrArg List.length t
    rw [List.length_take,List.length_take] at e
    omega
  rwa [List.take_of_length_le a,List.take_of_length_le b] at t

theorem generatedHead (h : edge p w k u) (g : edge p x l u)
    (a : w.length≤k) (v : Word) (q : current p w k=true::v) :
    k=l ∧ w=x ∧ current p x l=true::v := by
  obtain ⟨rfl,rfl⟩ := forcedInput h g a (by rw [q];simp)
  exact ⟨rfl,rfl,q⟩

theorem timing (p : Program) (w : Word) (a : k≤w.length) :
    edge p w k (Latch.Scan.span p 0 (3*w.length) (w.take k)) := by
  have e := Latch.Scan.runLength p 0 (w.take k) (w.drop k)
  rw [List.take_append_drop,limit,limit,List.length_take,Nat.min_eq_left a,Nat.zero_add,
    Nat.zero_add] at e
  rw [edge,reading _ _ a]
  exact e

theorem shared (p : Program) (v y : Word) (q : v.length=y.length) (w : Word) :
    let t := Latch.Scan.span p 0 (3*(w.length+v.length)) w
    edge p (w++v) w.length t ∧ edge p (w++y) w.length t := by
  have h := timing (k:=w.length) p (w++v) (by simp)
  have g := timing (k:=w.length) p (w++y) (by simp)
  rw [List.length_append,List.take_left] at h g
  rw [←q] at g
  exact ⟨h,g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age
