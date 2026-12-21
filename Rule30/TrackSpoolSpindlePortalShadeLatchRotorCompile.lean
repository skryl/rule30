import Rule30.TrackSpoolSpindlePortalShadeLatchRotorSlots

/-!
Compile a total endomorphism of the generated eight-state register.
The normalization follows LampStopOctaveCompiler. Here every swap
and merge has the same time and spatial cost, even when the chosen
command lists have different lengths.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade.Latch.Rotor.Control
def next (n : Nat) : Fin 8 := ⟨7-n,by omega⟩
def build (f : Fin 8 → Fin 8) : Nat → List Act
  | 0 => []
  | n+1 =>
    let j := next n
    if ¬∀k : Fin 8,k.val<j.val → f k≠f j then
      merge j (f j) ++ build f n
    else
      build (exchange j (f j) ∘ f) n ++ swap j (f j)

def compile (f : Fin 8 → Fin 8) := build f 8

theorem build_size (f : Fin 8 → Fin 8) (n : Nat) :
    width (build f n)=549*n ∧ ticks (build f n)=372*n := by
  induction n generalizing f with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [build]
    split
    · have r := merge_size (next n) (f (next n))
      have s := ih f
      rw [(size_append _ _).1,(size_append _ _).2]
      omega
    · have p := swap_size (next n) (f (next n))
      have r := ih (exchange (next n) (f (next n)) ∘ f)
      rw [(size_append _ _).1,(size_append _ _).2]
      omega

theorem size (f : Fin 8 → Fin 8) :
    width (compile f)=4392 ∧ ticks (compile f)=2976 := build_size f 8

private def Ready (f : Fin 8 → Fin 8) (n : Nat) :=
  ∀ i,i.val<n → (f i).val≤i.val ∧ f (f i)=f i

private theorem build_correct (n : Nat) (h : n≤8) (f : Fin 8 → Fin 8)
    (g : Ready f (8-n)) (i : Fin 8) (l : 8-n≤i.val ∨ f i=i) :
    run (build f n) i=f i := by
  induction n generalizing i f with
  | zero =>
    have e : f i=i := l.resolve_left (by omega)
    exact e.symm
  | succ n ih =>
    let j := next n
    have d : j.val=8-(n+1) := by change 7-n=8-(n+1);omega
    have e : j.val+1=8-n := by omega
    rw [build]
    split
    · rename_i u
      have v : ∃ k : Fin 8,k.val<j.val ∧ f k=f j := by
        apply Classical.byContradiction
        exact fun g => u (fun k hk r => g ⟨k,hk,r⟩)
      obtain ⟨k,hk,r⟩ := v
      change k.val<j.val at hk
      change f k=f j at r
      have c := g k (by omega)
      rw [r] at c
      have a : Ready f (8-n) := by
        intro t ht
        by_cases p : t=j
        · rw [p];exact ⟨by omega,c.2⟩
        exact g t (by omega)
      rw [run_append,merge_correct]
      by_cases p : i=j
      · rw [if_pos p,p]
        exact (ih (by omega) f a (f j) (.inr c.2)).trans c.2
      rw [if_neg p]
      exact ih (by omega) f a i (by omega)
    · rename_i u
      let y := exchange j (f j) ∘ f
      have w (t : Fin 8) (ht : t.val<j.val) : y t=f t := by
        have b := (g t (by omega)).1
        have a : f t≠f j := (Decidable.not_not.mp u) t ht
        simp only [y,Function.comp_apply,exchange,if_neg (show f t≠j by omega),if_neg a]
      have r : y j=j := by
        simp only [y,Function.comp_apply,exchange]
        split <;> simp [*]
      have a : Ready y (8-n) := by
        intro t ht
        by_cases p : t=j
        · rw [p,r];exact ⟨Nat.le_refl _,r⟩
        have t' : t.val<j.val := by omega
        have b := g t (by omega)
        rw [w t t',w (f t) (by omega)]
        exact b
      have b : 8-n≤i.val ∨ y i=i := by
        by_cases p : i=j
        · exact .inr (p.symm ▸ r)
        by_cases q : i.val<j.val
        · exact .inr ((w i q).trans (l.resolve_left (by omega)))
        exact .inl (by omega)
      rw [run_append,ih (by omega) y a i b,swap_correct]
      exact exchange_twice j (f j) (f i)

theorem correct (f : Fin 8 → Fin 8) (i : Fin 8) : run (compile f) i=f i :=
  build_correct 8 (by decide) f (by intro k hk;omega) i (.inl (by omega))

end Shade.Latch.Rotor.Control
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
