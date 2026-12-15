import Rule30.HiddenTileWindow

/-!
The reporting edge reads an actual cascade output. On the positive
branch all intervening cells have their ordinary idle values. These
values fill the finite interval from the timing stripe to the output.
-/
namespace Rule30.HiddenTile.Watch
open Ruler (frame)
open Phase (transit port)

theorem sample (n : Nat) (a b c : Bool) (t : Nat) (i : Int) (lo : edge n≤i-↑t) :
    run (board n a b c) t i=run (Cascade.seed n a b c) t (i-30) := by
  have h := upper n a b c t (i-↑t) lo
  rw [frame,frame,Int.sub_add_cancel,show i-↑t-30+↑t=i-30 by omega] at h
  exact h

theorem sequence (n : Nat) (a b c : Bool) :
    let x := board n a b c
    run x (transit n+11) 30=(a && b) ∧ run x (transit n+11) 31=(a ^^ b) ∧
    run x (transit n+23) 28=(!a && b) ∧ run x (time n) 26=(!a && b && !c) := by
  have h := Cascade.transport n a b c
  rw [Cascade.encoded] at h
  have g := layout n
  dsimp only
  rw [sample _ _ _ _ _ _ (by omega),sample _ _ _ _ _ _ (by omega),
    sample _ _ _ _ _ _ (by omega),sample _ _ _ _ _ _ (by omega),g.1]
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

def yes (n : Nat) := Cascade.seed n false true false

theorem mouth (n : Nat) :
    Strip (frame (yes n) (transit n+9)) (port n-28) 32 (Gate.raw true) := by
  obtain ⟨z,h⟩ := Cascade.contact n false true false
  have e : ∀ k, Cascade.raw false true false k%2^32=Gate.raw true := by decide +kernel
  have w := h.trim (by decide : 32≤35) (e z)
  intro i hi
  have g := layout n
  rw [frame,show port n-28+↑i+↑(transit n+9)= -27+↑i by omega]
  exact w i hi

theorem stable (n : Nat) (u : Nat) (hu : u≤23) (i : Int) (hi : i<port n-28) :
    frame (yes n) (transit n+9+u) i=lane false (transit n+9+u) (i-port n) := by
  induction u generalizing i with
  | zero =>
    rw [Nat.add_zero,yes,Cascade.stored _ _ _ _ (by omega) _ (by omega),
      braid,Cascade.labels,if_neg (by omega)]
    split <;> rfl
  | succ u ih =>
    let t := transit n+9+u
    have h := Gate.before (mouth n) u (by omega)
    rw [←Ruler.add] at h
    have v (r : Int) : lane false (u+9) r=lane false t (r-26) := by
      rw [lane,lane,clock,clock,show (u+9)%17=t%17 by unfold t Phase.transit;omega,
        show (r-26)%26=r%26 by omega]
    have f : frame (yes n) t (port n-28)=lane false t (-28) := h.1.trans (v (-2))
    have g (k : Int) (hk : k≤port n-28) :
        frame (yes n) t k=lane false t (k-port n) := by
      by_cases l : k=port n-28
      · rw [l,f,show port n-28-port n= -28 by omega]
      exact ih (by omega) k (by omega)
    have w : (frame (yes n) t (i+1) || frame (yes n) t (i+2))=
        (lane false t (i-port n+1) || lane false t (i-port n+2)) := by
      by_cases l : i+1=port n-28
      · rw [l,show i+2=port n-28+1 by omega,show i-port n+1= -2-26 by omega,
          show i-port n+2= -1-26 by omega,←v,←v]
        exact h.2
      rw [g _ (by omega),g _ (by omega),show i+1-port n=i-port n+1 by omega,
        show i+2-port n=i-port n+2 by omega]
    change frame (yes n) (t+1) i=lane false (t+1) _
    rw [advance,lane_next,localRule,localRule,g _ (by omega),w]

theorem fill (n : Nat) (i : Int) (lo : 0≤i) (hi : i<26) :
    run (board n false true false) (time n) i=lane false 15 (i-2) := by
  have g := layout n
  have h := stable n 23 (by decide) (i-↑(time n)-30) (by omega)
  rw [show transit n+9+23=time n by omega] at h
  rw [show run (board n false true false) (time n) i=
    frame (board n false true false) (time n) (i-↑(time n)) by
      rw [frame,Int.sub_add_cancel],upper _ _ _ _ _ _ (by omega)]
  change frame (yes n) (time n) _=_
  have m : time n%17=15%17 := by unfold Phase.transit at g;omega
  rw [h,lane,lane,clock,clock,m,show (i-↑(time n)-30-port n)%26=(i-2)%26 by omega]

end Rule30.HiddenTile.Watch
