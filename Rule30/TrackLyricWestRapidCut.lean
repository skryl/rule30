import Rule30.TrackLyricWestRapidStorage

/-! A common cut in the survey. On every input of length n+1 the
reader has finished its last nonempty survey pair by this tick and
is waiting for the empty pair. Different initial words have different
deadlines at this same clock value. -/
namespace Rule30.TrackLyric.West.Rapid
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1400

def last (w : Word) := 8^w.length-(Queue.body w+1)
def cut (p : CTS.Program) (n : Nat) := date p (8^n) 0 0
def pending (p : CTS.Program) (w : Word) := date p (last w) 0 0

variable {p : CTS.Program} {w v u : Word} {q k t n : Nat} {a : Bool}

theorem exactLast (w : Word) : last w+(Queue.body w+1)=8^w.length :=
  Nat.sub_add_cancel (West.size w)

theorem scan (h : q+(Queue.body w+1)=scale k (u++v)) (r : start p (trace p w) q false) :
    ∃s,s+(Queue.body w+1)=scale (k+u.length) v ∧ start p (trace p w) s false := by
  induction u generalizing q k with
  | nil => exact ⟨q,h,r⟩
  | cons a u ih =>
    let s := q+Queue.skip (3*k) a
    have e : s+(Queue.body w+1)=scale (k+1) (u++v) := by
      rw [show s=q+Queue.skip (3*k) a by rfl,Nat.add_right_comm,h,List.cons_append,←launch,
        ←launch,Queue.pop,Nat.mul_succ]
    have c : Slots.increment p q false a=s := by rw [Slots.increment,Digits.decoded h];rfl
    have y := cross (v:=u++v) h r c (Nat.lt_add_of_pos_right (Queue.positive _ _))
    rw [List.length_cons,show k+(u.length+1)=k+1+u.length by omega]
    exact ih e y

theorem startOf (p : CTS.Program) (u v : Word) :
    start p (trace p (u++v)) (last u) false ∧
      last u+(Queue.body (u++v)+1)=scale u.length v := by
  have g : 0+(Queue.body (u++v)+1)=scale 0 (u++v) := by simp [scale]
  obtain ⟨s,h,e⟩ := scan g (beginAt p _)
  have y : last u+(Queue.body (u++v)+1)=scale u.length v := by
    have a := exactLast u
    rw [Queue.append,Nat.pow_mul,show (2:Nat)^3=8 by rfl,scale,Nat.mul_add,Nat.mul_one]
    omega
  rw [Nat.zero_add] at h
  rw [Nat.add_right_cancel (h.trans y.symm)] at e
  exact ⟨e,y⟩

theorem skipLast (p : CTS.Program) (u : Word) (a : Bool) :
    Slots.increment p (last u) false a=last (u++[a]) ∧
      last u<8^u.length ∧ 8^u.length≤last (u++[a]) := by
  have g := (startOf p u [a]).2
  have d := exactLast u
  have e := exactLast (u++[a])
  rw [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.pow_succ] at e
  rw [Slots.increment,Digits.decoded g]
  rw [scale,Queue.body,Queue.body] at g
  simp only [Bool.false_eq_true,if_false,Queue.skip,Nat.pow_succ,Nat.pow_mul,
    show (2:Nat)^3=8 by rfl]
  cases a <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,if_false,if_true]
      at g ⊢ <;> omega

theorem split (l : w.length=n+1) : ∃u a,w=u++[a] ∧ u.length=n := by
  have e : (w.drop n).length=1 := by rw [List.length_drop,l];omega
  obtain ⟨a,y⟩ := List.length_eq_one_iff.mp e
  exact ⟨w.take n,a,by rw [←y,List.take_append_drop],by rw [List.length_take,l];omega⟩

theorem junction (p : CTS.Program) (u v : Word) (a : Bool) :
    cut p u.length≤pending p (u++[a]) ∧
      ready p (trace p (u++a::v)) ⟨last (u++[a]),false,false⟩ (cut p u.length) := by
  obtain ⟨y,e⟩ := startOf p u (a::v)
  obtain ⟨j,b,c⟩ := skipLast p u a
  have m := meet e y
  simp only [List.head?_cons,Slots.entry] at m
  obtain ⟨i,g,r,d⟩ := m
  have f := answered r (selected g (plenty false)) (by simp)
  rw [d,answer] at f
  simp only [if_true,j] at f
  have o : cut p u.length≤pending p (u++[a]) := by
    unfold cut pending
    rcases Nat.eq_or_lt_of_le c with a1|a1
    · rw [a1];exact Nat.le_refl _
    exact Nat.le_of_lt (ordered (Slots.wide ..) (by decide) a1)
  refine ⟨o,wait f (ordered g (plenty false) b) ?_⟩
  exact fun t _ x => tooEarly (Nat.lt_of_lt_of_le x o)

theorem barrier (p : CTS.Program) (l : w.length=n+1) :
    cut p n≤pending p w ∧ ready p (trace p w) ⟨last w,false,false⟩ (cut p n) := by
  obtain ⟨u,a,rfl,rfl⟩ := split l
  exact junction p u [] a

end Rule30.TrackLyric.West.Rapid
