import Rule30.QuickMixerFinite

/-!
The finite program needs only a finite patch. The same 2145-cell
left period and single zero on the right work for every program.
-/
namespace Rule30.Quick.Seven.Mixer
open Decade (Rail Pair pairs pull rewind)
open Lifetime (Aligned Effect background ground field)

private theorem sync : ∀ c b : Bool, pairs background (c,b) 7=field 10 (7+16) := by
  decide +kernel

private theorem once {r : Rail} {a : Nat} (h : Aligned r a) (p : Pair) :
    Aligned (pull r p) (a+286) := by
  have u (j : Nat) : pairs r p (j+a)=pairs background (pairs r p a) j := by
    induction j with
    | zero => rw [Nat.zero_add];rfl
    | succ j ih => rw [Nat.succ_add,pairs,ih,h];rfl
  have g (j : Nat) : pairs r p (j+7+a)=field 10 (j+7+16) := by
    induction j with
    | zero =>
      rw [Nat.zero_add,u]
      exact sync (pairs r p a).1 (pairs r p a).2
    | succ j ih =>
      rw [Nat.succ_add j 7,Nat.succ_add (j+7) a,Nat.succ_add (j+7) 16]
      rw [pairs,ih,h,
        Lifetime.backward 10 (j+7+16)]
      rfl
  intro i
  have y := g (i+279)
  rw [show i+279+7+a=i+(a+286) by omega,
    show i+279+7+16=i+143+143+16 by omega] at y
  have e : field 10 (i+143+143+16)=field 11 (i+16) := by
    have w := Lifetime.skew 18 (i+143)
    rw [Lifetime.skew 11 i] at w
    exact w
  exact congrArg Prod.fst (y.trans e)

private theorem solo : Effect 1 286 := by
  intro r a h f t
  exact once h _

set_option maxRecDepth 6000

private theorem thirty : Effect 30 2145 := Lifetime.short.add (solo.mul 6)
private theorem block : Effect 54 2574 := Lifetime.short.add thirty

def margin (n : Nat) := 16+2574*(n+1)+2145

theorem pinned (p : List Op) : Aligned (prelude (tape p)) (margin p.length) := by
  have a (p : List Op) : Aligned (tape p) (16+2574*(p.length+1)) := by
    induction p with
    | nil => exact block _ _ (show Aligned (ground 11) 16 from fun _ => rfl) Op.clear.schedule 0
    | cons o p ih =>
      rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc]
      exact block _ _ ih o.schedule 0
  exact thirty _ _ (a p) Sampler.rest 0

theorem fixed (p : List Op) : Periodic (tape p) (margin p.length) 2145 := by
  intro i l
  obtain ⟨j,rfl⟩ : ∃ j, i=j+margin p.length := ⟨i-margin p.length,by omega⟩
  rw [show j+margin p.length+2145=j+2145+margin p.length by omega,pinned,pinned]
  exact Lifetime.periodic _

end Rule30.Quick.Seven.Mixer
