import Rule30.QueueDialChorusSetup

/-! The true earlier pair is on the very same clock as the emitted later head. Only a fixed 191-bit reference supplies the plate, for any residual suffix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Flag (mark carries)
open Collision (machine root idle q)
set_option maxRecDepth 4096

open QueueVeto.Delivery (Job)
theorem spacing (c : Clock) (i j : Nat) : c.tap (i+j)+↑j≤c.tap i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := c.decreasing (show i+j<i+(j+1) by omega)
    omega

private theorem lane (v : Job) :
    v.clock.tap (v.i+192)<v.stage.j-175 := by
  have h := spacing v.clock (v.i+2) 190
  rw [v.taps.2] at h
  have := v.stage.distances
  rw [show v.i+192=v.i+2+190 from rfl]
  omega

theorem offset (u v : Word) (k : Nat) :
    age k (u++v)=age k u+2^(k+(u.length+1))*Binary.body v := by
  rw [age,age,Binary.appended,Nat.mul_add 2,Nat.add_right_comm _ _ 5,
    Nat.mul_add,Nat.pow_add _ k,Nat.pow_succ',Nat.mul_assoc (2^k) (2*2^u.length),
    Nat.mul_assoc 2]

variable {w : Word} (p : true∈w) (d : Nat)
include p

theorem later : ∃m,stamp w (early w d)=reference w d+2^(early w d+192)*m := by
  obtain ⟨v,e⟩ := prefixTape p d
  have u := time w (List.ne_nil_of_mem p) (early w d)
  rw [e,offset,prefixLength,show 191+1=192 from rfl] at u
  have a := initial w (early w d) (by have := indices w d;omega)
  have b : 2^(early w d)≤age (early w d) fixed := Nat.le_mul_of_pos_right _ (by omega : 0<2*Binary.body fixed+5)
  exact ⟨Binary.body v,by unfold reference;omega⟩

omit p in
private theorem visit (t : Job) (s : Line) (h : s.c=t.clock)
    (l : t.i+192<s.k+1) (n m a : Nat) (e : n=a+2^(t.i+192)*m) (v : t.t=t.c.P*a)
    (j : Int) (z : t.stage.j-175≤j) :
    s.clock.row n j=t.stage.plate j := by
  have k : t.clock.tap (t.i+192)<j := Int.lt_of_lt_of_le (lane t) z
  have f : s.ray<j := by rw [Line.ray,h];exact Int.lt_trans (t.clock.decreasing l) k
  have b : s.clock.row n j=s.c.row n j := s.same _ _ f
  rw [b,h,e,t.clock.periodic _ _ _ _ k]
  have y := congrFun t.actual j
  rw [v] at y
  exact y

theorem plate (j : Int) (l : (prior w d).stage.j-175≤j) :
    (clock w d).row (stamp w (early w d)) j=(prior w d).stage.plate j := by
  obtain ⟨m,e⟩ := later p d
  exact visit (prior w d) (line w d) rfl
    (show early w d+192<late w d+1 by have := (indices w d).2;omega)
    _ m (reference w d) e rfl j l

theorem aligned :
    let t := prior w d
    let c := clock w d
    c.tap (early w d+1)=t.stage.r ∧ c.tap (early w d+2)=t.stage.l ∧
    c.row (stamp w (early w d)) t.stage.r=true ∧
    c.row (stamp w (early w d)) t.stage.l=true := by
  let t := prior w d
  let s := line w d
  have u : early w d+2≤s.k+1 := by change early w d+2≤late w d+1;have := indices w d;omega
  have g := t.stage.distances
  dsimp only
  refine ⟨(s.taps _ (by omega)).trans t.taps.1,(s.taps _ u).trans t.taps.2,?_,?_⟩
  · rw [plate p d _ (by change t.stage.j-175≤t.stage.r;omega)]
    exact t.stage.path.head
  rw [plate p d _ (by change t.stage.j-175≤t.stage.l;omega)]
  exact t.stage.path.next

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
