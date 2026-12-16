import Rule30.FlareTidepoolGuard

/-! Each source-only diagnostic experiment transfers to the same
physical receiver, even when many perturbations occur. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open DoubleRelay.Bobbin.Track
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y z : Row} {a i j : Int} {t u n m k v : Nat}

structure Stage (x : Row) (t u : Nat) (y z : Row) : Prop where
  slot : Opens t
  time : u≤t
  safe : Guard x u y
  upper : ∀i : Int, 6-↑t+↑u≤i → z (i+Pin.shift t 6)=y i
  lower : ∀i : Int, i<6-↑t+↑u → z (i+Pin.shift t 6)=run (install t x) u (i+Pin.shift t 6)
  far : ∃r : Int, ∀j>r,z j=run (install t x) u j

theorem stage (x : Row) (l : Opens t) : Stage x t 0 (input x) (install t x) := by
  refine ⟨l,Nat.zero_le _,guard x,?_,fun _ _ => rfl,⟨0,fun _ _ => rfl⟩⟩
  intro i h
  exact preserved x l 0 i (by omega)

theorem Stage.agrees (h : Stage x t u y z) (d : u<t) (e : i≤6-↑t+↑u+1) :
    z (i+Pin.shift t 6)=run (install t x) u (i+Pin.shift t 6) := by
  by_cases f : i<6-↑t+↑u
  · exact h.lower i f
  rw [h.upper i (by omega),preserved x h.slot u i (by omega)]
  have o := h.slot
  have a := h.safe.quiet 0 i (by unfold Opens at *;omega)
  exact a

theorem Stage.next (h : Stage x t u y z) (l : u<t) :
    Stage x t (u+1) (Rule30.step y) (Rule30.step z) := by
  refine ⟨h.slot,l,h.safe.advance 1,?_,?_,?_⟩
  · intro i e
    exact Echo.translate (d:=6-↑t+↑u) h.upper 1 (i:=i) (by omega)
  · intro i e
    rw [run,Rule30.step,Rule30.step,
        show i+Pin.shift t 6-1=(i-1)+Pin.shift t 6 by omega,
        show i+Pin.shift t 6+1=(i+1)+Pin.shift t 6 by omega,
        h.agrees l (by omega),h.agrees l (by omega),h.agrees l (by omega)]
  obtain ⟨r,f⟩ := h.far
  refine ⟨r+1,fun j e => ?_⟩
  rw [run,Rule30.step,Rule30.step,f _ (by omega),f _ (by omega),f _ (by omega)]

theorem Stage.advance (h : Stage x t u y z) (l : u+n≤t) :
    Stage x t (u+n) (run y n) (run z n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih (by omega)).next (by omega)

theorem Stage.fire (h : Stage x t u y z) (l : 19≤a) (b : Bool) :
    Stage x t u (Echo.switch y 0 a b) (Echo.switch z 0 (a+Pin.shift t 6) b) := by
  have e := h.time
  refine ⟨h.slot,e,h.safe.switch l b,?_,?_,?_⟩
  · intro i g
    cases b
    · exact h.upper i g
    rw [Echo.switch,Echo.switch,if_pos rfl,if_pos rfl,Quiet.Beam.veto,
      Quiet.Beam.veto,run,run,h.upper _ g]
    simp only [show i+Pin.shift t 6=a+Pin.shift t 6 ↔ i=a by omega]
  · intro i g
    rw [Echo.switch_rest _ _ _ (by omega),run,h.lower _ g]
  obtain ⟨r,f⟩ := h.far
  refine ⟨max r (a+Pin.shift t 6),fun j g => ?_⟩
  rw [Echo.switch_rest _ _ _ (by omega),run,f _ (by omega)]

theorem Stage.switch (h : Stage x t u y z) (n : Nat) (e : u+n≤t) (l : 19≤a) (b : Bool) :
    Stage x t (u+n) (Echo.switch y n a b) (Echo.switch z n (a+Pin.shift t 6) b) :=
  (h.advance e).fire l b

theorem Stage.timeAt (h : Stage x t u y z) : Stage x t t (run y (t-u)) (run z (t-u)) := by
  have g := h.advance (n:=t-u) (by have := h.time;omega)
  rwa [Nat.add_sub_of_le h.time] at g

theorem Stage.sample (h : Stage x t u y z) :
    run z (t-u) (Pin.place t)=run y (t-u) 6 := by
  have g := h.timeAt.upper 6 (by omega)
  rwa [show 6+Pin.shift t 6=Pin.place t by unfold Pin.shift;omega] at g

theorem Stage.west (h : Stage x t u y z) (l : i<Pin.place t) :
    run z (t-u) i=run (install t x) t i := by
  have g := h.timeAt.lower (i-Pin.shift t 6) (by unfold Pin.shift;omega)
  rwa [Int.sub_add_cancel] at g

theorem Stage.port (h : Stage x t u y z) : Pin.Port (run z (t-u)) (Pin.place t) := by
  have q := Pin.cover (input x) t 6
  rw [←constructed x h.slot] at q
  constructor
  · intro i l
    rw [h.west (by omega),q.1 _ l]
  rw [←q.2]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases b : j<9
  · rw [Center.word_bit _ _ b,Center.word_bit _ _ b,h.west (by omega)]
  have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt b)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
