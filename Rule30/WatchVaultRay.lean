import Rule30.WatchVaultLayers

/-!
A two-site reader on a rightward ray distinguishes any two different
store visits, even after an arbitrarily long common spatial prefix.
The reader is launched from the unmodified periodic loop. Its length
for a bounded number of visits is independent of their starting time.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

open FeedRail
open Diagonal.Packets.Ground renaming right → ray

/-- The effective symbol at the end of the left controller. -/
def key (r : Row) (u : Nat) : Bool × Bool :=
  (ray r u 1,ray r u 1 || ray r u 2)

theorem shield {r q : Row} {n : Nat} (low : ∀ j≤0,r j=q j)
    (read : ∀ u<n,key r u=key q u) :
    ∀ j≤0,ray r n j=ray q n j := by
  induction n with
  | zero => simpa only [ray,run,Int.natCast_zero,Int.add_zero] using low
  | succ n ih =>
    have k := read n (by omega)
    have prior := ih (fun u e => read u (by omega))
    intro j hj
    rw [Diagonal.Packets.Ground.step,Diagonal.Packets.Ground.step,prior j hj]
    by_cases z : j=0
    · rw [z,localRule,localRule]
      exact congrArg (fun v : Bool × Bool => ray q n 0 ^^ v.2) k
    rw [prior (j+1) (by omega)]
    by_cases y : j= -1
    · rw [y,show (-1:Int)+2=1 by decide]
      rw [show ray r n 1=ray q n 1 from congrArg Prod.fst k]
    rw [prior (j+2) (by omega)]

theorem cover {r q : Row} {n : Nat} (low : ∀ j≤0,r j=q j)
    (read : ∀ u<n,key r u=key q u) (w : Nat) :
    ∀ i≤(↑n:Int)+↑w,frame r n w i=frame q n w i := by
  intro i hi
  have h := shield low read (i-↑w-↑n) (by omega)
  rw [ray,ray,show i-↑w-↑n+↑n=i-↑w by omega] at h
  exact h

def bound (d m : Nat) := window d m*(invert d).ticks

/-- The indicated prefix of the moving trace suffices for every pair
in a window of m+1 visits. -/
theorem trace {s : Slot} {x : Nat} (h : s.pattern.has x) (d start m : Nat)
    (i j : Fin (m+1))
    (e : ∀ u<bound d m,
      key (looping (invert d) (data [invert d] x (start+i.val))) u =
      key (looping (invert d) (data [invert d] x (start+j.val))) u) :
    i=j := by
  let c := invert d
  let b := window d m
  have a := (visit h c (start+i.val)).1
  have z := (visit h c (start+j.val)).1
  have eq := cover (r:=looping c (data [c] x (start+i.val)))
    (q:=looping c (data [c] x (start+j.val))) (by
      intro k hk
      simp only [looping,forever,Loop.source,build,if_pos hk]) e (b*c.span)
  apply successive h d (start+b) m
  rw [show start+b+i.val=start+i.val+b by omega,show start+b+j.val=start+j.val+b by omega,
    data_add,data_add [invert d] x (start+j.val)]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases l : k<window d m
  · have tick : 1≤c.ticks := by unfold Cmd.ticks;omega
    have g : b≤b*c.ticks := by simpa using Nat.mul_le_mul_left b tick
    have h' := eq (1+↑k) (by change (1:Int)+↑k≤↑(b*c.ticks)+↑(b*c.span);unfold b at *;omega)
    change frame _ (b*c.ticks) _ _=frame _ (b*c.ticks) _ _ at h'
    rw [(visit a c b).2,(visit z c b).2,looping,looping,forever,forever,Loop.source,Loop.source,
      Control.right,Control.right] at h'
    rw [h']
  rw [decide_eq_false l]
  simp only [Bool.false_and]

end Rule30.Watched.Control.Motion.Vault.Ray
