import Rule30.CompassQueueFlareRetryMatch
import Rule30.QuickLibrarySteer

/-! A guard at fixed sites on the eastbound steering background.
The two possible sample times hold for every eastern continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
open Quick.Seven.Library.Steer (Present base wall)
open Packet (Has evolve)

def lane (k r i : Nat) :=
  if i+r<k then base (↑i-(↑k+25*↑r))
  else (evolve 0xaa9c7f2a30b39 r).testBit (i+20-(k+r))

def edge (t : Nat) := base (-11-25*↑t)

def Wind (x : Row) (t : Nat) :=
  x (-11)=edge t ∧
  ∀ i : Nat,i+t%11<t/11+32 → x ↑i=lane (t/11) (t%11) i

variable {x : Row} {k r : Nat}

theorem field (g : Present x ↑k true) (u : r<11) :
    Wind (run x r) (11*k+r) := by
  constructor
  · rw [g.shield _ _ (by omega),wall,edge]
    unfold base
    congr 2
    omega
  intro i hi
  rw [show (11*k+r)%11=r by omega,show (11*k+r)/11=k by omega] at hi ⊢
  rw [lane]
  split
  · rw [g.shield _ _ (by omega),wall]
  rename_i e
  have w : Has x (↑k-20) 52 0xaa9c7f2a30b39 := by
    intro j hj
    by_cases l : j<20
    · rw [g.below _ (by omega),wall,show (↑k:Int)-20+↑j-↑k=↑j-20 by omega]
      exact (show ∀ j : Fin 20, (0xaa9c7f2a30b39:Nat).testBit j.val=base (↑j.val-20)
        by decide +kernel) ⟨j,l⟩
    have a := g.window (j-20) (by change j-20<32;omega)
    rw [show (↑k:Int)-20+↑j=↑k+↑(j-20:Nat) by omega,←a]
    have d := @Nat.testBit_shiftRight 20 (j-20) 0xaa9c7f2a30b39
    rw [show 20+(j-20)=j by omega] at d
    exact d.symm
  have f := w.after (m:=52-2*r) r (by omega) (i+20-(k+r)) (by omega)
  rw [show (↑k:Int)-20+↑r+↑(i+20-(k+r):Nat)=↑i by omega] at f
  exact f.symm

theorem glide (g : Present x ↑k true) (u : Nat) : Wind (run x u) (11*k+u) := by
  have p := g.repeat (u/11)
  change Present (run x (11*(u/11))) (↑k+1*↑(u/11:Nat)) true at p
  rw [Int.one_mul,←Int.natCast_add] at p
  have q := field p (Nat.mod_lt u (by decide : 0<11))
  rw [←run_add,Nat.div_add_mod,show 11*(k+u/11)+u%11=11*k+u by omega] at q
  exact q

theorem cold (g : Present x 0 true) (u : Nat) : Wind (run x u) u := by
  simpa using glide (k:=0) g u

theorem vetoWind (g : Present x 0 true) {d : Nat} {j : Int}
    (a : d≤11*k) (b : ↑k+31+↑(11*k-d:Nat)<j) (u : Nat) :
    Wind (run (Copy.flip (run x d) j) u) (d+u) := by
  have f (s : Nat) (p : d+s≤11*k) (i : Int) (h : i<↑k+32) :
      run (Copy.flip (run x d) j) s i=run x (d+s) i := by
    rw [run_add]
    apply light_cone
    intro r _ _
    rw [Copy.flip,if_neg (by omega)]
  by_cases e : d+u≤11*k
  · constructor
    · rw [f u e _ (by omega),(cold g _).1]
    intro i hi
    rw [f u e _ (by omega)]
    exact (cold g _).2 _ hi
  let v := 11*k-d
  have p := g.repeat k
  change Present (run x (11*k)) (0+1*↑k) true at p
  rw [Int.one_mul,Int.zero_add,←Nat.add_sub_of_le a] at p
  have q : Present (run (Copy.flip (run x d) j) v) ↑k true := by
    constructor
    · intro i h
      rw [f v (by unfold v;omega) _ (by omega)]
      exact p.below _ h
    intro i h
    change i<32 at h
    rw [f v (by unfold v;omega) _ (by omega)]
    exact p.window i h
  have l := glide q (u-v)
  rw [←run_add,show v+(u-v)=u by unfold v;omega,
      show 11*k+(u-v)=d+u by unfold v;omega] at l
  exact l

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
