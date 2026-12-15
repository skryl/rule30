import Rule30.WatchHeadCanalAnthemPin
import Rule30.WatchHeadCanalAnthemDistance

/-! A continuously free eastern region. Beginning at the next
launch, arbitrarily many sites in the east may be remade on
every tick. The receiver clock and westward packets remain
governed by local Rule 30. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem

structure Free (n : Nat) (u : Choices) (y : Nat → Row) : Prop where
  earlier : ∀t<1038,y t=path n u t
  start : ∀i≤site n+520,y 1038 i=path n u 1038 i
  update : ∀t,1038≤t → ∀i≤site n+520,y (t+1) i=Rule30.step (y t) i

variable {n : Nat} {u : Choices} {y : Nat → Row}

theorem evolves (n : Nat) (u : Choices) (t : Nat) (l : 254≤t) :
    path n u (t+1)=Rule30.step (path n u t) := by
  simp only [path,if_neg (by omega : ¬t<18),if_neg (by omega : ¬t<118),
    if_neg (by omega : ¬t<254),if_neg (by omega : ¬t+1<18),
    if_neg (by omega : ¬t+1<118),if_neg (by omega : ¬t+1<254),
    show t+1-254=t-254+1 by omega]
  rfl

theorem standard (n : Nat) (u : Choices) : Free n u (path n u) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun t l i _ => congrFun (evolves n u t (by omega)) i⟩

/-- An explicit family with a free bit at every eastern site and tick. -/
def extended (n : Nat) (u : Choices) (east : Nat → Row) : Nat → Row
  | 0 => path n u 0
  | t+1 => if t+1<1038 then path n u (t+1) else
      fun i => if i≤site n+520 then Rule30.step (extended n u east t) i else east (t+1) i

theorem extension (n : Nat) (u : Choices) (east : Nat → Row) :
    Free n u (extended n u east) ∧
      ∀t,1038≤t → ∀i,site n+520<i → extended n u east t i=east t i := by
  have p (t : Nat) (h : t<1038) : extended n u east t=path n u t := by
    cases t with
    | zero => rfl
    | succ t => rw [extended,if_pos h]
  have q (t : Nat) (h : 1038≤t+1) (i : Int) (e : i≤site n+520) :
      extended n u east (t+1) i=Rule30.step (extended n u east t) i := by
    rw [extended,if_neg (by omega),if_pos e]
  refine ⟨⟨p,?_,fun t h => q t (by omega)⟩,?_⟩
  · intro i e
    rw [show 1038=1037+1 from rfl,q _ (by decide) _ e,p _ (by decide),
      evolves _ _ 1037 (by decide)]
  intro t l i h
  cases t with
  | zero => omega
  | succ t => rw [extended,if_neg (by omega),if_neg (by omega)]

namespace Free
variable (g : Free n u y)
include g

theorem cone {k : Nat} (l : 1038≤k) (d : Nat) (i : Int) (h : i+↑d≤site n+520) :
    y (k+d) i=run (y k) d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc,g.update _ (by omega) _ (by omega),run,Rule30.step,Rule30.step,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem agrees (t : Nat) (i : Int) (h : i+↑t≤site n+1558) : y t i=path n u t i := by
  induction t generalizing i with
  | zero => rw [g.earlier _ (by decide)]
  | succ t ih =>
    by_cases a : t+1<1038
    · rw [g.earlier _ a]
    by_cases b : t+1=1038
    · rw [b];exact g.start _ (by omega)
    rw [g.update _ (by omega) _ (by omega),evolves _ _ _ (by omega),Rule30.step,Rule30.step,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem carries {k : Nat} {b : Int} (l : 1038≤k) (h : b≤site n)
    (p : Pulse (y k) b) (m : Nat) :
    (∀i<129*m,¬hit (y (k+i)) (b-41*↑m)) ∧ Pulse (y (k+129*m)) (b-41*↑m) := by
  induction m generalizing k b with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact ⟨fun _ z => by omega,p⟩
  | succ m ih =>
    have v : Pulse (y (k+129)) (b-41) := by
      apply p.transfer.2.copy
      intro i e
      exact (g.cone l 129 i (by omega)).symm
    have r := ih (k:=k+129) (b:=b-41) (by omega) (by omega) v
    rw [show 129*(m+1)=129+129*m by omega,←Nat.add_assoc,
      show b-41*↑(m+1:Nat)=b-41-41*↑m by omega]
    refine ⟨?_,r.2⟩
    intro i e
    by_cases f : i<129
    · rw [hit,g.cone l i _ (by omega),g.cone l i _ (by omega)]
      exact p.transfer.1.dark m i f
    rw [show k+i=k+129+(i-129) by omega]
    exact r.1 _ (by omega)

end Free
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
