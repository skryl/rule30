import Rule30.ForwardLoomSeamEarly

/-! Choose an arbitrarily long pending tail. The contradiction
already occurs while the observable alarm and the missed-beat
test are both still negative. -/
namespace Rule30.ForwardLoom.Strip
open Seam
open Watched (alarm)

def Clear (x : Row) (s : Nat) :=
  ∀t≤s,¬alarm.fires (run x t) ∧ (t%2=0 → run x t 0=true)

theorem quiet {k j m l s : Nat} (h : j≤m) (e : s<40*(m-j)+35) :
    let x := run (seed (laterInput k m l)) (contact k j)
    Clear x s ∧ Clear (changeOne x) s := by
  have a := later_mark k m l
  have b := negative k j m l
  have u := on b.negative
  have q (t : Nat) (d : t%2=0) :
      2*(10*k+20*j+12+t/2)+1=contact k j+t := by unfold contact;omega
  constructor
  · intro t p
    rw [←run_add]
    refine ⟨a.2.1.1.2 _ (by unfold contact finalTick;omega),fun d => ?_⟩
    rw [←q t d]
    exact a.2.2.1.2 _ (by omega)
  intro t p
  rw [(substitute k j m l h).2,←run_add]
  refine ⟨fun v => silent b.negative ⟨_,v⟩,fun d => ?_⟩
  rw [←q t d]
  exact u.1 _

theorem finite_window {k j r m l d n p c : Nat} {a : Int} (h : j+r≤m)
    (g : 0<d) (v : c≤p) (a₀ : 2≤a)
    (length : a+↑(40*r+15:Nat)≤↑(n*d:Nat))
    (front : 2+(40*r+15)%p≤(40*r+15)/p*c)
    (before : n*d+p<40*(m-j)+35) :
    let x := run (seed (laterInput k m l)) (contact k j)
    Clear x (n*d+p) ∧ Clear (changeOne x) (n*d+p) ∧
      ¬(Stock x a d n p c ∧ Stock (changeOne x) a d n p c) := by
  obtain ⟨f,t⟩ := quiet (k:=k) (l:=l) (by omega : j≤m) before
  exact ⟨f,t,phase_barrier h g v a₀ length front⟩

end Rule30.ForwardLoom.Strip
