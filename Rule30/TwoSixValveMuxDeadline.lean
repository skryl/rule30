import Rule30.TwoSixValveMuxBoot

/-!
Serial acquisition starts once the protected rays and the
stationary key are available. It finishes before discovery of
the last three rays, so the existing synchronized launch time
needs no change.
-/
namespace Rule30.Two.Six.Valve.Mux.Boot
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)
open Scout (Found Line)

variable {s : Board} {x : Channels} {r w : Tape} {a b t n i j : Nat} {u v : Line}

theorem Built.sound (h : Calibrated s) (f : Known s x i) (e : Built x w b i t r) :
    t+2≤b+2*2^i+i ∧ ∃ a, t=a+i ∧ Locked s r i a ∧ Raw s w i a := by
  induction e with
  | start => exact ⟨Nat.le_refl _,_,rfl,fun _ z => by omega,fun _ z => by omega⟩
  | @more i t n r _ g ih =>
    obtain ⟨z,a,rfl,l,u⟩ := ih (fun _ _ b => f _ _ (by omega))
    obtain ⟨d,y,p⟩ := soon h f l w
    have k := g.bound p
    rw [Nat.pow_succ] at y ⊢
    exact ⟨by omega,a+n,by omega,kept h f l u g⟩

theorem build (h : Calibrated s) (f : Known s x i) (w : Tape) (b : Nat) :
    ∃ t r, Built x w b i t r := by
  induction i with
  | zero => exact ⟨_,_,.start⟩
  | succ i ih =>
    obtain ⟨t,r,e⟩ := ih (fun _ _ l => f _ _ (by omega))
    obtain ⟨_,a,rfl,g,_⟩ := e.sound h (fun _ _ l => f _ _ (by omega))
    obtain ⟨d,_,p⟩ := soon h f g w
    obtain ⟨k,y⟩ := Scout.least ⟨d,p⟩
    exact ⟨_,_,e.more (n:=k) y⟩

theorem Built.unique {q : Tape} (e : Built x w b i t r) (g : Built x w b i a q) :
    t=a ∧ r=q := by
  induction e generalizing a q with
  | start => cases g;exact ⟨rfl,rfl⟩
  | more _ y ih =>
    cases g with
    | more z p =>
      obtain ⟨rfl,rfl⟩ := ih z
      rw [Nat.le_antisymm (y.bound p.1) (p.bound y.1)]
      exact ⟨rfl,rfl⟩

theorem later (h : Calibrated s) (f : Found s i u) (g : Scout.Grow s u v) :
    u.now+2^i+1≤v.now := by
  obtain ⟨p,rfl⟩ := f.sound h
  have e := p.start
  have y := Nat.le_mul_of_pos_right (2^u.width) (show 0<Scout.gap s u by unfold Scout.gap;omega)
  rw [(p.more g).2.2]
  omega

theorem slack (h : Calibrated s) (f : Found s (i+3) v) :
    ∃ u, Found s i u ∧ u.now+7*2^i+3≤v.now := by
  cases f with
  | more f z =>
    cases f with
    | more e y =>
      cases e with
      | more g x =>
        have q := later h g x
        have r := later h (g.more x) y
        have t := later h ((g.more x).more y) z
        rw [Nat.pow_succ] at r
        rw [Nat.pow_succ,Nat.pow_succ] at t
        exact ⟨_,g,by omega⟩

def Prepared (s : Board) (w : Tape) (i : Nat) (v : Line) (r : Tape) :=
  ∃ u, Found s i u ∧ ∃ t, Built (Scout.taps s u) w (max u.now (i+3)) i t r ∧ t≤v.now

theorem prepare (h : Calibrated s) (f : Found s (i+3) v) (w : Tape) :
    ∃ r, Prepared s w i v r := by
  obtain ⟨u,g,e⟩ := slack h f
  have y : Known s (Scout.taps s u) i := g.signal h
  obtain ⟨t,r,l⟩ := build h y w (max u.now (i+3))
  have m := (l.sound h y).1
  have k := Nat.lt_two_pow_self (n:=i)
  exact ⟨_,_,g,_,l,by omega⟩

theorem Prepared.ready (h : Calibrated s) (e : Prepared s w i v r) :
    ∃ a, a+i≤v.now ∧ Locked s r i a ∧ Raw s w i a := by
  obtain ⟨u,g,t,b,l⟩ := e
  obtain ⟨_,a,rfl,y⟩ := b.sound h (g.signal h)
  exact ⟨_,l,y⟩

theorem Prepared.unique {q : Tape} (e : Prepared s w i v r) (f : Prepared s w i v q) :
    r=q := by
  obtain ⟨_,g,_,x,_⟩ := e
  obtain ⟨_,l,_,y,_⟩ := f
  rw [g.unique l] at x
  exact (x.unique y).2

end Rule30.Two.Six.Valve.Mux.Boot
