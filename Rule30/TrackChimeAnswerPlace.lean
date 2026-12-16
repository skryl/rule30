import Rule30.TrackChimeAnswerRow

namespace Rule30.TrackChime.Answer
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)
open Steer.Duet (Send First read flight)
open Pulse137 (P M bank lead weight write valid Clear sig align R fits before after ender cap
  guard packed tailBits Terminal Lane Safe)

/-! The first active block controls the receiver. Every
earlier empty block is exactly the undisturbed plate. -/

structure At (x : Row) (j : Int) (v : Stream) : Prop where
  far : 28≤j
  phase : j%137=28
  below : ∀i<j,x i=Steer.base i
  band : ∀i : Nat,i<(blocks v).length → x (j+↑i)=((blocks v)[i]?).getD false

variable {x : Row} {j : Int} {v : Stream} {t : Pair}

theorem setup (r : Nat) (h : fits v.length r) : At (install v r) 28 v :=
  ⟨by decide,by decide,west v r h,expose v r h⟩

theorem At.head (h : At x j (t::v)) (i : Nat) (l : i<548) :
    x (j+↑i)=cell t i := by
  rw [h.band _ (by rw [blocks,List.length_append,tile_size];omega),blocks,
    List.getElem?_append_left (by rw [tile_size];omega),tile,List.getElem?_ofFn,dif_pos l]
  rfl

theorem idle (n : Nat) : cell (false,false) n=Steer.base (28+↑n) := by
  rw [cell]
  by_cases a : n=166
  · rw [a];decide +kernel
  rw [if_neg a]
  split
  · rename_i t;rw [t];decide +kernel
  rfl

theorem At.input (h : At x j (t::v)) : Input x j t :=
  ⟨h.far,h.phase,h.below,fun i l => h.head i (by omega)⟩

theorem At.skip (h : At x j ((false,false)::v)) : At x (j+548) v := by
  have := h.far
  have := h.phase
  refine ⟨by omega,by omega,?_,?_⟩
  · intro i l
    by_cases a : i<j
    · exact h.below _ a
    let n := (i-j).toNat
    have e : i=j+↑n ∧ n<548 := by unfold n;omega
    rw [e.1,h.head n e.2,idle,Steer.base,Steer.base]
    congr 2;omega
  intro i l
  rw [show j+548+↑i=j+↑(548+i:Nat) by omega,h.band _
    (by rw [blocks,List.length_append,tile_size];omega),blocks,
    List.getElem?_append_right (by rw [tile_size];omega),tile_size,Nat.add_sub_cancel_left]

theorem At.escape (h : At x j []) : Steer.Present x (j+109) true := by
  have q := h.phase
  have a (i : Nat) (l : i<144) : x (j+↑i)=guard i := by
    rw [h.band _ (by rw [blocks,Pulse137.cap_size];omega),blocks,cap,List.getElem?_ofFn,dif_pos l]
    rfl
  constructor
  · intro i l
    by_cases b : i<j
    · rw [h.below _ b,Steer.wall,Steer.base,Steer.base];congr 2;omega
    let n := (i-j).toNat
    have e : i=j+↑n ∧ n<109 := by unfold n;omega
    rw [e.1,a _ (by omega),Pulse137.guard,if_pos e.2,Steer.wall,Steer.base,Steer.base]
    congr 2;omega
  intro i l
  change i<32 at l
  rw [show j+109+↑i=j+↑(109+i:Nat) by omega,a _ (by omega),Pulse137.guard,if_neg (by omega)]
  simp only [Nat.add_sub_cancel_left]



end Rule30.TrackChime.Answer
