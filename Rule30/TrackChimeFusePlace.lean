import Rule30.TrackChimeFuseRow

namespace Rule30.TrackChime.Fuse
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
The first active slot changes the traveling mode after 20 ticks. -/

open Packet (Has)

structure At (x : Row) (j : Int) (v : Word) : Prop where
  far : 77≤j
  phase : j%137=77
  below : ∀i<j,x i=Steer.base i
  band : ∀i : Nat,i<(blocks v).length → x (j+↑i)=((blocks v)[i]?).getD false

variable {x : Row} {j : Int} {v : Word} {t : Bool}

theorem setup (r : Nat) (h : fits v.length r) : At (install v r) 77 v :=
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

theorem At.escape (h : At x j []) : Steer.Present x (j+60) true := by
  have q := h.phase
  have a (i : Nat) (l : i<92) : x (j+↑i)=guard i := by
    rw [h.band _ (by rw [blocks,cap_size];omega),blocks,cap,List.getElem?_ofFn,dif_pos l]
    rfl
  constructor
  · intro i l
    by_cases b : i<j
    · rw [h.below _ b,Steer.wall,Steer.base,Steer.base];congr 2;omega
    let n := (i-j).toNat
    have e : i=j+↑n ∧ n<60 := by unfold n;omega
    rw [e.1,a _ (by omega),guard,if_pos e.2,Steer.wall,Steer.base,Steer.base]
    congr 2;omega
  intro i l
  change i<32 at l
  rw [show j+60+↑i=j+↑(60+i:Nat) by omega,a _ (by omega),guard,if_neg (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem At.before (h : At x j (true::v)) (i : Int) (l : i<j+14) : x i=Steer.base i := by
  by_cases a : i<j
  · exact h.below _ a
  have := h.phase
  let n := (i-j).toNat
  have e : i=j+↑n ∧ n<14 := by unfold n;omega
  have z : ∀k : Fin 14,contact true k.val=Steer.base (77+↑k.val) := by decide +kernel
  rw [e.1,h.head _ (by omega),z ⟨n,e.2⟩,Steer.base,Steer.base]
  congr 2;dsimp;omega

theorem At.window (h : At x j (true::v)) : Has x (j-26) 62 0x2a228ca4ee725f91 := by
  have q := h.phase
  intro i l
  by_cases t : i<26
  · rw [h.below _ (by omega),show Steer.base (j-26+↑i)=Steer.base (51+↑i) by
      unfold Steer.base;congr 2;omega]
    exact (by decide +kernel : ∀k : Fin 26,(0x2a228ca4ee725f91:Nat).testBit k.val=
      Steer.base (51+↑k.val)) ⟨i,t⟩
  rw [show j-26+↑i=j+↑(i-26:Nat) by omega,h.head _ (by omega)]
  exact (by decide +kernel : ∀k : Fin 62,26≤k.val →
    (0x2a228ca4ee725f91:Nat).testBit k.val=contact true (k.val-26)) ⟨i,l⟩
      (Nat.le_of_not_lt t)

theorem At.turn (h : At x j (true::v)) :
    Steer.Present (run x 20) (j+12) false := by
  have u := h.window.after (m:=22) 20 (by decide)
  obtain ⟨lo,hi⟩ := (u.replace (m:=18+4) (b:=Plan.Packed.join 1 18 0xc2ce 8)
    (by decide) (by decide +kernel)).split
  rw [show j-26+↑(20:Nat)+↑(18:Nat)=j+12 by omega] at hi
  refine ⟨?_,hi⟩
  intro i l
  by_cases w : i<j-6
  · have q : run x 20 i=run (Steer.wall 0) 20 i := by
      apply light_cone
      intro y _ e
      rw [h.before _ (by omega),Steer.wall,Int.sub_zero]
    have := h.phase
    rw [q,Steer.run_wall,Steer.wall,Steer.wall,Steer.base,Steer.base]
    congr 2;omega
  let n := (i-(j-6)).toNat
  have q : j-26+↑(20:Nat)+↑n=i ∧ n<18 := by unfold n;omega
  have e := lo n q.2
  rw [q.1,show (0xc2ce:Nat).testBit n=Steer.base (↑n-18) from
    (by decide +kernel : ∀k : Fin 18,(0xc2ce:Nat).testBit k.val=Steer.base (↑k.val-18))
      ⟨n,q.2⟩] at e
  rw [←e,Steer.wall]
  congr 1;omega

end Rule30.TrackChime.Fuse
