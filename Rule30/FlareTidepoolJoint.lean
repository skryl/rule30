import Rule30.FlareTidepoolMovie

/-! Restartable Tidepool link. It is enough to retain an eastern
light cone and the western wall expected at the aperture. One
intervention at a time can be added, provided there is room to
restart the eleven-tick drive before the next intervention. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open Center (word_bit)
open Center.Reverse (short)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
set_option Elab.async false
variable {x y : Row} {a i j s : Int} {t u n k : Nat}

/-- The aperture is `t` ticks away. The mounted row `y` is translated
by `s` sites relative to the source row `x`. -/
structure Joint (x y : Row) (s : Int) (t : Nat) : Prop where
  source : Pool x
  port : Pin.Port (run y t) (6+s)
  east : ∀v : Nat, ∀i : Int, 6-↑t+↑v≤i → run y v (i+s)=run x v i

namespace Joint

theorem load (x : Row) (l : Opens t) :
    Joint (input x) (install t x) (Pin.shift t 6) t := by
  refine ⟨pool x,?_,fun v i h => preserved x l v i (by omega)⟩
  rw [constructed x l,show 6+Pin.shift t 6=Pin.place t by unfold Pin.shift;omega]
  exact Pin.cover ..

theorem read (z : Joint x y s t) : run y t (6+s)=run x t 6 := z.east t 6 (by omega)

theorem touched (z : Joint x y s t) (a : Int) (u n : Nat)
    (e : 6-↑t+↑(u+n)≤i) :
    run (veto y u (a+s)) n (i+s)=run (veto x u a) n i := by
  induction n generalizing i with
  | zero =>
    rw [run,run,veto,veto,z.east u i (by omega)]
    simp only [show i+s=a+s ↔ i=a by omega]
  | succ n ih =>
    rw [run,run,Rule30.step,Rule30.step,
      show i+s-1=(i-1)+s by omega,show i+s+1=(i+1)+s by omega,
      ih (i:=i-1) (by omega),ih (i:=i) (by omega),ih (i:=i+1) (by omega)]

theorem shared (z : Joint x y s t) (g : Recovery t u k a) (v : Nat)
    (f : ∀j : Int,j<6-↑t+↑(u+k+v) →
      run (veto y u (a+s)) (k+v) (j+s)=run y (u+k+v) (j+s))
    (e : u+k+v<t) (l : i≤6-↑t+↑(u+k+v)+1) :
    run (veto y u (a+s)) (k+v) (i+s)=run y (u+k+v) (i+s) := by
  by_cases b : i<6-↑t+↑(u+k+v)
  · exact f i b
  rw [z.touched _ _ _ (by omega),z.east _ _ (by omega),
    run_add _ k v,run_add _ (u+k) v]
  exact past (resetAfter z.source g.aligned g.remote)
    (reset z.source _ g.aligned) g.slotAfter v (by omega) _ (by omega)

theorem west (z : Joint x y s t) (g : Recovery t u k a) (v : Nat)
    (e : u+k+v≤t) (l : i<6-↑t+↑(u+k+v)) :
    run (veto y u (a+s)) (k+v) (i+s)=run y (u+k+v) (i+s) := by
  induction v generalizing i with
  | zero =>
    have r := g.remote
    rw [Nat.add_zero,Nat.add_zero,clear _ _ _ (by omega)]
  | succ v ih =>
    have f {j : Int} := z.shared g (i:=j) v (fun p h => ih (by omega) h) (by omega)
    rw [←Nat.add_assoc,←Nat.add_assoc,run,run,Rule30.step,Rule30.step,
      show i+s-1=(i-1)+s by omega,show i+s+1=(i+1)+s by omega,
      f (j:=i-1) (by omega),f (j:=i) (by omega),f (j:=i+1) (by omega)]

theorem edited (z : Joint x y s t) (g : Recovery t u k a) :
    Joint (run (veto x u a) k) (run (veto y u (a+s)) k) s (t-(u+k)) := by
  have h := g.early
  refine ⟨resetAfter z.source g.aligned g.remote,?_,?_⟩
  · have f (i : Int) (l : i<6+s) :
        run (run (veto y u (a+s)) k) (t-(u+k)) i=run y t i := by
      have q := z.west g (i:=i-s) (t-(u+k)) (by omega) (by omega)
      rwa [Int.sub_add_cancel,Nat.add_sub_of_le h,run_add _ k] at q
    constructor
    · intro i l
      rw [f _ (by omega),z.port.1 _ l]
    rw [←z.port.2]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases b : j<9
    · rw [word_bit _ _ b,word_bit _ _ b,f _ (by omega)]
    have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt b)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) d)]
  intro v i l
  rw [←run_add,←run_add]
  exact z.touched _ _ _ (by omega)

theorem skip (z : Joint x y s t) (g : Recovery t u k a) :
    Joint (run x (u+k)) (run y (u+k)) s (t-(u+k)) := by
  have h := g.early
  refine ⟨reset z.source _ g.aligned,?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le h]
    exact z.port
  intro v i l
  rw [←run_add,←run_add]
  exact z.east _ _ (by omega)

end Joint
end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
