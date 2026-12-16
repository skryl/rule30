import Rule30.TrackLyricWestRapidCut

/-! A lower bound for controllers that follow exactly this schedule
and do not read any raw cells between scheduled dates. Such a
controller can use the exact clock, change its state at every tick
and process scheduled observations in any way. -/
namespace Rule30.TrackLyric.West.Rapid
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1300

def listens (p : CTS.Program) (f : Nat → Bool) (t : Nat) :=
  let c := register p f t
  hit p c.q t (shift c.live) ∨ hit p c.q t (shift c.live+1)

def firstAfter (p : CTS.Program) (w : Word) (s t : Nat) :=
  s≤t ∧ listens p (trace p w) t ∧ ∀u,s≤u → u<t → ¬listens p (trace p w) u

theorem pendingAt (p : CTS.Program) (u v : Word) (a : Bool) :
    firstAfter p (u++a::v) (cut p u.length) (pending p (u++[a])) := by
  obtain ⟨e,g⟩ := junction p u v a
  have r (t : Nat) (l : cut p u.length≤t) (y : t≤pending p (u++[a])) :
      register p (trace p (u++a::v)) t=⟨last (u++[a]),false,false⟩ :=
    (wait g l (fun _ _ h => tooEarly (Nat.lt_of_lt_of_le h y))).1
  refine ⟨e,?_,?_⟩
  · simp only [listens,r _ e (Nat.le_refl _)]
    exact .inl (selected (Slots.wide ..) (by decide))
  intro j l h
  simp only [listens,r j l (Nat.le_of_lt h)]
  have x := tooEarly (c:=⟨last (u++[a]),false,false⟩) (p:=p) h
  exact fun b => b.elim x.1 x.2

theorem pendingUnique (p : CTS.Program) {u v : Word} (l : u.length=v.length)
    (e : pending p u=pending p v) : u=v := by
  have a := exactLast u
  have b := exactLast v
  have y := (decode (Slots.wide p (last u)) (by decide : 0<8)).1
  have z := (decode (Slots.wide p (last v)) (by decide : 0<8)).1
  unfold pending at e
  rw [e,z] at y
  rw [l] at a
  exact West.recover (by omega)

structure Scheduler (p : CTS.Program) (domain : Word → Prop) (σ : Type) where
  state : Word → Nat → σ
  tick : σ → Nat → σ
  asks : σ → Nat → Bool
  follows : ∀w,domain w → ∀t,asks (state w t) t=true ↔ listens p (trace p w) t
  silent : ∀w,domain w → ∀t,asks (state w t) t=false → state w (t+1)=tick (state w t) t

variable {p : CTS.Program} {domain : Word → Prop} {σ : Type} {w v : Word} {s t r n : Nat}

theorem synchronized (S : Scheduler p domain σ) (x : domain w) (y : domain v)
    (l : firstAfter p w s t) (h : firstAfter p v s r)
    (e : S.state w s=S.state v s) : t=r := by
  have f (j : Nat) (b : s≤j) (c : j≤t) (d : j≤r) : S.state w j=S.state v j := by
    induction b with
    | refl => exact e
    | @step j m ih =>
      have a : S.asks (S.state w j) j=false := by
        apply Bool.eq_false_iff.mpr
        intro z
        exact l.2.2 j m c ((S.follows _ x _).mp z)
      have b : S.asks (S.state v j) j=false := by
        apply Bool.eq_false_iff.mpr
        intro z
        exact h.2.2 j m d ((S.follows _ y _).mp z)
      rw [S.silent _ x _ a,S.silent _ y _ b,ih (by omega) (by omega)]
  rcases Nat.lt_trichotomy t r with a|a|a
  · have b := (S.follows _ x t).mpr l.2.1
    rw [f t l.1 (Nat.le_refl _) (Nat.le_of_lt a)] at b
    exact False.elim (h.2.2 _ l.1 a ((S.follows _ y _).mp b))
  · exact a
  have b := (S.follows _ y r).mpr h.2.1
  rw [←f r h.1 (Nat.le_of_lt a) (Nat.le_refl _)] at b
  exact False.elim (l.2.2 _ h.1 a ((S.follows _ x _).mp b))

theorem firstCut (p : CTS.Program) (l : w.length=n+1) :
    firstAfter p w (cut p n) (pending p w) := by
  obtain ⟨u,a,rfl,rfl⟩ := split l
  exact pendingAt p u [] a

theorem identifies (S : Scheduler p domain σ) (x : domain w) (y : domain v)
    (l : w.length=n+1) (h : v.length=n+1)
    (e : S.state w (cut p n)=S.state v (cut p n)) : w=v :=
  pendingUnique p (l.trans h.symm) (synchronized S x y (firstCut _ l) (firstCut _ h) e)

end Rule30.TrackLyric.West.Rapid
