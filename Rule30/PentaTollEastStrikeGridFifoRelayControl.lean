import Rule30.PentaTollEastStrikeGridFifoRelay

/-! Exact live feedback observables. A single raw bit written by
one command drives the time of the following read. There is a
stationary alarm for a stop and no ordinary-operation alarms. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Relay
open Block (Bit packet)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

variable {p : Program} {n r : Nat}

theorem registers (h : Controller.Repeats p n r) (b : Bit) (u : List Bool) (j : Nat) :
    let x := (install p n r b).row u
    let y := run x (524288*(3*j))
    y 5=(stored p b x j).isSome ∧ y 7=(stored p b x j).getD false := by
  dsimp only
  have q := runs (seed h b u) (3*j)
  rw [state] at q
  rw [if_pos (show 3*j%3=0 by omega),show 3*j/3=j by omega] at q
  have a : ∀v,let z := Two.Feedback.Five.packet (packet none v)
      z.testBit 5=v.isSome ∧ z.testBit 7=v.getD false := by
    rintro (_|(_|_)) <;> exact ⟨rfl,rfl⟩
  exact ⟨(Stem.sample q 5 (by decide)).trans (a _).1,(Stem.sample q 7 (by decide)).trans (a _).2⟩

theorem sample (x : Row) (j : Nat) (a : Bool) :
    Dual.second (some a) (low x j) (high x j)=some (pickup x (3*j+a.toNat)) := by
  cases a <;> simp [Dual.second,low,high]

theorem feedback (h : Controller.Repeats p n r) (b : Bit) (u : List Bool) (j : Nat) (a : Bool) :
    let x := (install p n r b).row u
    let y := run x (524288*(3*j+2))
    let z := run x (524288*(3*(j+1)))
    let v := run x (524288*(3*j+a.toNat)+69108) 168
    let d := p j a v
    stored p b x j=some a →
      Block.occupied y=true ∧ y 7=a ∧ y 3=v ∧ z 5=d.isSome ∧ z 7=d.getD false := by
  dsimp only
  intro l
  have q := runs (seed h b u) (3*j+2)
  rw [state] at q
  rw [if_neg (show ¬(3*j+2)%3=0 by omega),if_neg (show ¬(3*j+2)%3=1 by omega),
    show (3*j+2)/3=j by omega,l,sample] at q
  have v := Dual.bits _ _ q
  have z := registers h b u (j+1)
  dsimp only at z
  rw [update a l] at z
  exact ⟨v.1,v.2.1,v.2.2,z⟩

theorem difference (h : Controller.Repeats p n r) (u : List Bool) (j : Int) :
    (install p n r (some false)).row u j≠(install p n r (some true)).row u j ↔ j=7 := by
  rw [built h,built h,Controller.row,Controller.row]
  by_cases l : j<0
  · simp [l,show j≠7 by omega]
  by_cases d : j<8
  · rw [if_neg l,if_neg l,if_pos d,if_pos d]
    have a : ∀i : Fin 8,
        ((Two.Feedback.Five.packet (packet none (some false))).testBit i.val≠
         (Two.Feedback.Five.packet (packet none (some true))).testBit i.val ↔ i.val=7) :=
      by decide +kernel
    exact (a ⟨j.toNat,by omega⟩).trans (by change j.toNat=7 ↔ j=7;omega)
  simp [l,d,show j≠7 by omega]

theorem leap (h : Controller.Repeats p n r) (b : Bit) (t : Nat) :
    let x := (install p n r b).row []
    run x t (TrackLyric.Leap.site t)=true ↔ ∃k,t=524288*k+69556 ∧ stored p b x (k/3)=none := by
  have e : TrackLyric.Leap.clear ((install p n r b).row []) 8 := by
    intro j l
    rw [east h _ _ _ l]
    simp
  dsimp only
  rw [TrackLyric.Leap.pin e]
  apply exists_congr
  intro k
  have a := pin h b [] k
  dsimp only at a
  rw [←run_add,a,vacant]

theorem listener (h : Controller.Repeats p n r) (b : Bit) (u : List Bool) (j t : Nat) :
    let x := (install p n r b).row u
    stored p b x j=none → 524288*(3*j)≤t →
      ∃v,t≤v ∧ v<t+524288 ∧ Plate.alarm.fires (run x v) := by
  dsimp only
  intro e l
  let k := (t+454750)/524288
  have d : j≤k/3 := by unfold k;omega
  have y := persists e (k/3-j)
  rw [Nat.add_sub_of_le d] at y
  exact ⟨524288*k+69537,by unfold k;omega,by unfold k;omega,(exactTimes h b u _).mpr ⟨k,rfl,y⟩⟩

theorem anytime (h : Controller.Repeats p n r) (b : Bit) (u : List Bool) (t : Nat) :
    let x := (install p n r b).row u
    (∃v,t≤v ∧ Plate.alarm.fires (run x v)) ↔ ∃j,stored p b x j=none := by
  dsimp only
  constructor
  · rintro ⟨v,_,e⟩
    obtain ⟨k,_,a⟩ := (exactTimes h b u v).mp e
    exact ⟨_,a⟩
  rintro ⟨j,a⟩
  obtain ⟨v,l,_,e⟩ := listener h b u j (t+524288*(3*j)) a (by omega)
  exact ⟨v,by omega,e⟩

/-- Repeated table, always write. A new live reading enters at
every step, with its date decided by the previous physical write. -/
def loop (f : Dual.Logic) : Program := fun _ a b => some (Dual.accept f a b)
theorem periodic (f : Dual.Logic) : Controller.Repeats (loop f) 0 1 :=
  ⟨by decide,fun _ _ => rfl⟩

def bit (f : Dual.Logic) (a : Bool) (x : Row) : Nat → Bool
  | 0 => a
  | j+1 =>
    let v := bit f a x j
    Dual.accept f v (pickup x (3*j+v.toNat))

theorem infinite (f : Dual.Logic) (a : Bool) (x : Row) (j : Nat) :
    stored (loop f) (some a) x j=some (bit f a x j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [update _ ih];rfl

theorem continueAt (f : Dual.Logic) (a : Bool) (x : Row) (j : Nat) (v w : Bool)
    (hv : v=bit f a x j) (hw : w=bit f a x (j+1)) :
    w=Dual.accept f v (pickup x (3*j+v.toNat)) := by
  rw [hv,hw,bit]

theorem value (f : Dual.Logic) (a : Bool) (u : List Bool) (j : Nat) :
    let x := (install (loop f) 0 1 (some a)).row u
    run x (524288*(3*j)) 5=true ∧ run x (524288*(3*j)) 7=bit f a x j := by
  have h := registers (periodic f) (some a) u j
  dsimp only at h
  rw [infinite] at h
  simpa only [Option.getD_some,Option.isSome_some] using h

theorem chain (f : Dual.Logic) (a : Bool) (u : List Bool) (j : Nat) :
    let x := (install (loop f) 0 1 (some a)).row u
    let y := run x (524288*(3*j))
    let z := run x (524288*(3*(j+1)))
    y 5=true ∧ z 7=Dual.accept f (y 7) (pickup x (3*j+(y 7).toNat)) :=
  ⟨(value f a u j).1,continueAt f a _ j _ _ (value f a u j).2 (value f a u (j+1)).2⟩

theorem quiet (f : Dual.Logic) (a : Bool) (u : List Bool) (t : Nat) :
    ¬Plate.alarm.fires (run ((install (loop f) 0 1 (some a)).row u) t) := by
  intro h
  obtain ⟨k,_,d⟩ := (exactTimes (periodic f) (some a) u t).mp h
  rw [infinite] at d
  contradiction

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Relay
