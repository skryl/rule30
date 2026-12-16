import Rule30.CopperAriaVeto

/-! From the targeted launch onward on this same orbit, every real high of every subsequent terminal cycle encloses a complete stationary observation. -/
namespace Rule30.Copper.Aria
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Mirror (tape)
open Bellows (terminal listen)
variable {r x y j i : Nat}

private theorem equalTime (p q : Socket) (u : Word) (k : Nat) (h : p.prog=q.prog) :
    p.time u k=q.time u k := by
  unfold Socket.time Socket.strobe Socket.period Socket.power Socket.halves Socket.width
  rw [h]

theorem same (r x y k : Nat) :
    Bellows.time x y k=(rig r x y).time (tape x y) k :=
  equalTime (Forte.rig x y) _ _ _ rfl

theorem base (r x y k : Nat) : Bellows.time x y k≤date r x y k := by
  have w (q : Socket) (d : Nat) (u : Word) : q.time u k≤launch q d u k := by
    rw [Socket.time,launch,Refrain.instant,Nat.mul_add]
    exact Nat.le_add_right _ _
  rw [same r]
  exact w (rig r x y) (delta r x y) (tape x y)

theorem grows (r x y : Nat) {a b : Nat} (g : a≤b) : date r x y a≤date r x y b := by
  induction b with
  | zero => rw [show a=0 by omega];exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le g with h|h
    · rw [h];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (strict r x y b))

theorem limit (q : Socket) (d : Nat) (u : Word) (i : Nat)
    (e : age 0 u≤2^i) (s : 6≤(state q.prog u i).tape.length) :
    3*launch q d u i≤4*q.time u i := by
  have l : 2^6≤body (state q.prog u i).tape+1 := Nat.le_trans
    (Nat.pow_le_pow_right (by decide) s) (Queue.Binary.bounds _).1
  have h : 13*2^i≤age i (state q.prog u i).tape := by
    rw [age,Nat.mul_comm 13]
    exact Nat.mul_le_mul_left _ (by omega)
  have b := Refrain.bound (carrier q d u) i
  rw [launch,Socket.time,Nat.mul_left_comm 3,Nat.mul_left_comm 4]
  apply Nat.mul_le_mul_left
  unfold Refrain.instant Socket.strobe Queue.Binary.elapsed
  omega

theorem stretch (r : Nat) (e : terminal x y j) (l : i<40)
    (h : High (Scale.initial x y) (j+i)) :
    3*date r x y (j+i)≤4*Bellows.time x y (j+i) := by
  rw [same r]
  have a : age 0 (tape x y)≤2^(j+i) :=
    Nat.le_trans (reserve e) (Nat.pow_le_pow_right (by decide) (by omega))
  apply limit (rig r x y) (delta r x y) (tape x y) (j+i) a
  change 6≤(iterateSource CTS.next (Scale.initial x y) (j+i)).tape.length
  unfold terminal at e
  rw [Code.plus,e]
  rw [High,Code.plus,e] at h
  exact Refrain.room _ _ l h

theorem doubles (r : Nat) (e : terminal x y j) (l : i<40)
    (h : High (Scale.initial x y) (j+i)) :
    2*date r x y (j+i)≤date r x y (j+i+1) := by
  have a := stretch r e l h
  have f : 2≤Bellows.growth i := by unfold Bellows.growth;repeat' first | split | decide
  have p := Nat.mul_le_mul_right (Bellows.time x y (j+i))
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) f)
  have w := Nat.le_trans p (Nat.le_trans (Bellows.long e i l h) (base r _ _ _))
  omega

theorem window (r x y : Nat) (h : x≤y) (N : Nat) (e : Chant.due (rig r x y)≤N) :
    ∃t,N≤t ∧ t+13<2*N ∧ listen (row r x y) t := by
  have z := (supplies r x y).trans (decide_eq_true h)
  rw [installed] at z ⊢
  exact Bellows.doubling _ _ z N e

theorem everyHigh (a : terminal x y r) (e : terminal x y j) (g : r≤j)
    (l : i<40) (h : High (Scale.initial x y) (j+i)) :
    ∃t,date r x y (j+i)≤t ∧ t+13<date r x y (j+i+1) ∧ listen (row r x y) t := by
  rcases Nat.eq_or_lt_of_le (show r≤j+i by omega) with f|f
  · obtain ⟨m,n,_,b,_⟩ := received a
    rw [←f]
    exact ⟨_,Nat.le_of_lt m,by omega,b⟩
  have u := Nat.lt_of_lt_of_le (beforeNext a) (grows r x y (show r+1≤j+i from f))
  obtain ⟨t,p,q,z⟩ := window r x y (Bellows.positive e) (date r x y (j+i)) (by omega)
  exact ⟨t,p,Nat.lt_of_lt_of_le q (doubles r e l h),z⟩

end Rule30.Copper.Aria
