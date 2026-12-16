import Rule30.TrackChimePulse137Row

namespace Rule30.TrackChime.Pulse137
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

/-! An inactive slot is transparent to all lower sites.
The first active slot changes the traveling mode after four ticks. -/

open Packet (Has)

structure At (x : Row) (j : Int) (v : Word) : Prop where
  far : 28≤j
  phase : j%137=28
  below : ∀i<j,x i=Steer.base i
  band : ∀i : Nat,i<(blocks v).length → x (j+↑i)=((blocks v)[i]?).getD false

variable {x : Row} {j : Int} {v : Word} {t : Bool}

theorem setup (r : Nat) (h : fits v.length r) : At (install v r) 28 v :=
  ⟨by decide,by decide,west v r h,expose v r h⟩

theorem At.head (h : At x j (t::v)) (i : Nat) (l : i<548) :
    x (j+↑i)=contact t i := by
  rw [h.band _ (by rw [blocks,List.length_append,tile_size];omega),blocks,
    List.getElem?_append_left (by rw [tile_size];omega),tile,List.getElem?_ofFn,dif_pos l]
  rfl

theorem At.skip (h : At x j (false::v)) : At x (j+548) v := by
  have := h.far
  have := h.phase
  refine ⟨by omega,by omega,?_,?_⟩
  · intro i l
    by_cases a : i<j
    · exact h.below _ a
    let n := (i-j).toNat
    have e : i=j+↑n ∧ n<548 := by unfold n;omega
    rw [e.1,h.head n e.2,contact,if_neg (by simp),Steer.base,Steer.base]
    congr 2;omega
  intro i l
  rw [show j+548+↑i=j+↑(548+i:Nat) by omega,h.band _
    (by rw [blocks,List.length_append,tile_size];omega),blocks,
    List.getElem?_append_right (by rw [tile_size];omega),tile_size,Nat.add_sub_cancel_left]

theorem At.escape (h : At x j []) : Steer.Present x (j+109) true := by
  have q := h.phase
  have a (i : Nat) (l : i<144) : x (j+↑i)=guard i := by
    rw [h.band _ (by rw [blocks,cap_size];omega),blocks,cap,List.getElem?_ofFn,dif_pos l]
    rfl
  constructor
  · intro i l
    by_cases b : i<j
    · rw [h.below _ b,Steer.wall,Steer.base,Steer.base];congr 2;omega
    let n := (i-j).toNat
    have e : i=j+↑n ∧ n<109 := by unfold n;omega
    rw [e.1,a _ (by omega),guard,if_pos e.2,Steer.wall,Steer.base,Steer.base]
    congr 2;omega
  intro i l
  change i<32 at l
  rw [show j+109+↑i=j+↑(109+i:Nat) by omega,a _ (by omega),guard,if_neg (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem At.before (h : At x j (true::v)) (i : Int) (l : i<j+210) : x i=Steer.base i := by
  by_cases a : i<j
  · exact h.below _ a
  have := h.phase
  let n := (i-j).toNat
  have e : i=j+↑n ∧ n<210 := by unfold n;omega
  have z : ∀k : Fin 210,contact true k.val=Steer.base (28+↑k.val) := by decide +kernel
  rw [e.1,h.head _ (by omega),z ⟨n,e.2⟩,Steer.base,Steer.base]
  congr 2;dsimp;omega

theorem At.turn (h : At x j (true::v)) :
    Steer.Present (run x 4) (j+209) false := by
  have p : Has x (j+202) 16 0xcde7 := by
    intro i l
    rw [show j+202+↑i=j+↑(202+i:Nat) by omega,h.head _ (by omega)]
    exact (by decide +kernel : ∀v : Fin 16,
      (0xcde7:Nat).testBit v.val=contact true (202+v.val)) ⟨i,l⟩
  have u := p.after (m:=8) 4 (by decide)
  obtain ⟨lo,hi⟩ := (u.replace (m:=3+4) (b:=Plan.Packed.join 1 3 1 8)
    (by decide) (by decide +kernel)).split
  rw [show j+202+↑(4:Nat)+↑(3:Nat)=j+209 by omega] at hi
  refine ⟨?_,hi⟩
  intro i l
  by_cases v : i<j+206
  · have q : run x 4 i=run (Steer.wall 0) 4 i := by
      apply light_cone
      intro y _ e
      rw [h.before _ (by omega),Steer.wall,Int.sub_zero]
    have := h.phase
    rw [q,Steer.run_wall,Steer.wall,Steer.wall,Steer.base,Steer.base]
    congr 2;omega
  let n := (i-(j+206)).toNat
  have q : j+202+↑(4:Nat)+↑n=i ∧ n<3 := by unfold n;omega
  have e := lo n q.2
  rw [q.1,show (1:Nat).testBit n=Steer.base (↑n-3) from
    (by decide +kernel : ∀v : Fin 3,(1:Nat).testBit v.val=Steer.base (↑v.val-3)) ⟨n,q.2⟩] at e
  rw [←e,Steer.wall]
  congr 1;omega



end Rule30.TrackChime.Pulse137
