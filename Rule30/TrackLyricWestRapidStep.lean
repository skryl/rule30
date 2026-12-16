import Rule30.TrackLyricWestRapidMeet

/-! The exact transitions between consecutive command scans. After
the first productive command an empty pair reports once and disables
all future scans. -/
namespace Rule30.TrackLyric.West.Rapid
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Slots (increment reopen)
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 1100

variable {p : CTS.Program} {f : Nat → Bool} {t s q i j d r k n : Nat}
  {c : Mark} {live a b : Bool} {w v : Word}

theorem cross (h : q+(Queue.body w+1)=scale k (a::v))
    (u : start p (trace p w) q live)
    (choice : increment p q live a=n) (l : q<n) : start p (trace p w) n live := by
  have m := meet h u
  simp only [List.head?_cons,Slots.entry] at m
  obtain ⟨i,g,r,e⟩ := m
  have f := answered r (selected g (plenty live)) (by simp)
  rw [e,answer] at f
  simp only [if_true,choice] at f
  exact nextSlot f (ordered g (plenty live) l)

theorem activate (h : q+(Queue.body w+1)=scale k [])
    (u : start p (trace p w) q false)
    (choice : reopen p q=n) (l : q<n) : start p (trace p w) n true := by
  have m := meet h u
  simp only [List.head?_nil,TrackPairRead.code] at m
  obtain ⟨i,g,r,e⟩ := m
  have f := answered r (selected g (plenty false)) (by simp)
  rw [e,answer] at f
  simp only [if_true,Bool.false_eq_true,if_false,choice] at f
  exact nextSlot f (ordered g (plenty false) l)

theorem reset (y : 0<q) (l : i<Slots.span p q)
    (u : ready p f ⟨q,true,false⟩ (date p q i 5)) (e : f (date p q i 5)=true) :
    rings p f (date p q i 5) ∧ ∀s,rings p f s → s=date p q i 5 := by
  let t := date p q i 5
  have z : hit p q t 5 := selected l (by decide)
  have b : register p f (t+1)=blank := by
    change register p f (date p q i 5+1)=_
    rw [register,u.1,update,e]
    split
    · rfl
    rename_i h
    exact False.elim (h z)
  have g (r : Nat) (a : t<r) : register p f r=blank := by
    induction a with
    | refl => exact b
    | @step r c ih =>
      have old {d : Nat} (d1 : d<8) : ¬hit p 0 r d := by
        intro h
        have p1 : r<t := by rw [←h.2];exact ordered h.1 d1 y
        exact Nat.not_lt_of_le (Nat.le_of_succ_le c) p1
      rw [register,ih,update]
      split
      · rename_i e
        exact False.elim (old (by decide : 1<8) e)
      split
      · rename_i e
        exact False.elim (old (by decide : 0<8) e)
      rfl
  constructor
  · rw [rings,u.1];exact ⟨z,rfl,rfl,e⟩
  intro s m
  rcases Nat.lt_trichotomy s t with x|x|x
  · exact False.elim (u.2 s x m)
  · exact x
  rw [rings,g s x] at m
  exact False.elim (Bool.false_ne_true m.2.1)

theorem done (h : q+(Queue.body w+1)=scale k []) (y : 0<q)
    (u : start p (trace p w) q true) :
    ∃i,i<Slots.span p q ∧ trace p w (date p q i 5)=true ∧
      rings p (trace p w) (date p q i 5) ∧ ∀s,rings p (trace p w) s → s=date p q i 5 := by
  have m := meet h u
  simp only [List.head?_nil,TrackPairRead.code] at m
  obtain ⟨i,g,r,e⟩ := m
  exact ⟨i,g,e,reset y g r e⟩

theorem past (u : start p f q live) (d : rings p f t) : q<t := by
  have r : date p q 0 (shift live)≤t :=
    Nat.le_of_not_gt fun h => u.2 t h d
  have z : q<(q+1)^3 := Nat.lt_of_lt_of_le (Nat.lt_succ_self q)
    (by simpa using Nat.pow_le_pow_right (by omega : 0<q+1) (by decide : 1≤3))
  exact Nat.lt_of_lt_of_le z (Nat.le_trans (small ..) r)

theorem beginAt (p : CTS.Program) (f : Nat → Bool) : start p f 0 false := by
  have a : ready p f blank 0 := ⟨rfl,fun _ h => by omega⟩
  exact nextSlot a (Nat.zero_le _)

end Rule30.TrackLyric.West.Rapid
