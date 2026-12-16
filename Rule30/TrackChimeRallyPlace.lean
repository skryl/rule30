import Rule30.TrackChimeRallyRow

namespace Rule30.TrackChime.Rally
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

/-! Strip invariant at the first unexamined slot. Each inactive
block is an exact continuation of the western plate. -/

structure At (x : Row) (j : Int) (s : List Slot) : Prop where
  far : 23≤j
  phase : j%137=23
  below : ∀i<j,x i=Steer.base i
  band : ∀i : Nat,i<(strip s).length → x (j+↑i)=((strip s)[i]?).getD false

variable {x : Row} {j : Int} {s : List Slot} {k : Slot}

theorem setup (m : Nat) (h : fits s m) : At (install s m) 23 s :=
  ⟨by decide,by decide,west s m h,expose s m h⟩

theorem At.head (h : At x j (k::s)) (i : Nat) (l : i<548) :
    x (j+↑i)=if i=78 then armed k else if i=438 then decide (k≠.retry)
      else Steer.base (23+↑i) := by
  rw [h.band _ (by rw [strip,List.length_append,tile_size];omega),strip,
    List.getElem?_append_left (by rw [tile_size];omega),tile,List.getElem?_ofFn,dif_pos l]
  rfl

theorem At.skip (h : At x j (.off::s)) : At x (j+548) s := by
  have := h.far
  have := h.phase
  refine ⟨by omega,by omega,?_,?_⟩
  · intro i l
    by_cases a : i<j
    · exact h.below _ a
    let n := (i-j).toNat
    have e : i=j+↑n ∧ n<548 := by unfold n;omega
    rw [e.1,h.head n e.2,show Steer.base (j+↑n)=Steer.base (23+↑n) by
      unfold Steer.base;congr 2;omega]
    split
    · rename_i t;rw [t];decide
    split
    · rename_i t;rw [t];decide
    rfl
  intro i l
  rw [show j+548+↑i=j+↑(548+i:Nat) by omega,h.band _
    (by rw [strip,List.length_append,tile_size];omega),strip,
    List.getElem?_append_right (by rw [tile_size];omega),tile_size,Nat.add_sub_cancel_left]

theorem At.guard (h : At x j []) : Steer.Present x (j+525) true := by
  have q := h.phase
  have t (i : Nat) (l : i<560) :
      x (j+↑i)=if i<525 then Steer.base (23+↑i) else (Steer.body true).testBit (i-525) := by
    rw [h.band _ (by rw [strip,cap,List.length_ofFn];omega),strip,cap,
      List.getElem?_ofFn,dif_pos l]
    rfl
  constructor
  · intro i l
    by_cases a : i<j
    · rw [h.below _ a,Steer.wall,Steer.base,Steer.base];congr 2;omega
    let n := (i-j).toNat
    have e : i=j+↑n ∧ n<525 := by unfold n;omega
    rw [e.1,t _ (by omega),if_pos e.2,Steer.wall,Steer.base,Steer.base]
    congr 2;omega
  intro i l
  change i<32 at l
  rw [show j+525+↑i=j+↑(525+i:Nat) by omega,t _ (by omega),if_neg (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem At.before (h : At x j (k::s)) (i : Int) (l : i<j+78) : x i=Steer.base i := by
  by_cases a : i<j
  · exact h.below _ a
  have := h.phase
  let n := (i-j).toNat
  have e : i=j+↑n ∧ n<78 := by unfold n;omega
  rw [e.1,h.head _ (by omega),if_neg (by omega),if_neg (by omega),Steer.base,Steer.base]
  congr 2;omega

end Rule30.TrackChime.Rally
