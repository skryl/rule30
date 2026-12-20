import Rule30.LampStopQuintDigitUp

/-! A limitation on programming by choosing cuts. The two orders have the same literal tape. -/
namespace Rule30.LampStop.Quint.Digit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8000

def arc (w l : Nat) (t : Trace) (s : Tape) :=
  Rec.concat w.testBit l (Repeat.unscan t s)

private theorem chain (u v : Trace) (s : Tape) :
    Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,Repeat.unscan,ih,Repeat.unscan]

theorem combine {w l v k z : Nat} {t u f : Trace} (s : Tape)
    (a : w%2^l=z%2^l) (b : Repeat.manyBits t (z >>> l) % 2^k=v%2^k)
    (c : u ++ walk t v.testBit k=f) :
    arc w l t (arc v k u s)=arc z (l+k) f s := by
  have h : ∀i<k,arc v k u s i=v.testBit i := fun _ l => if_pos l
  have j : ∀i<k,arc v k u s i=fillTrace t (z >>> l).testBit i := by
    intro i hi
    have e := congrArg (fun m : Nat => m.testBit i) b
    simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] at e
    rw [h i hi,Repeat.many_ok,e]
  funext i
  by_cases p : i<l
  · have e := congrArg (fun m : Nat => m.testBit i) a
    simp only [Nat.testBit_mod_two_pow,decide_eq_true p,Bool.true_and] at e
    rw [arc,Rec.concat,if_pos p,arc,Rec.concat,if_pos (by omega),e]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show l≤i by omega)
  rw [arc,Rec.concat,if_neg p,Nat.add_sub_cancel_left]
  by_cases m : r<k
  · have e := Zero.Cycle.undo j t r m
    rw [Repeat.unpacked,Nat.testBit_shiftRight] at e
    rw [e,arc,Rec.concat,if_pos (by omega)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k≤r by omega)
  change drop (Repeat.unscan _ _) k j=_
  rw [Guard.Stable.after,cover h,arc,Rec.tail,←chain,c,arc,Rec.concat,
    if_neg (by omega),show l+(k+j)-(l+k)=j by omega]

def cycleBits : Nat := 0xc2a2e3c185261df

theorem riseSlot (s : Tape) :
    rise (slot s) = arc cycleBits 60 (Twin.train pulse [] 3) s := by
  exact combine (w:=plate) (l:=48) (v:=word) (k:=12) (t:=rewind) (u:=pulse.take 12)
    s (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem slotRise (s : Tape) :
    slot (rise s) = arc cycleBits 60 (Twin.train pulse [] 3) s := by
  exact combine (w:=word) (l:=12) (v:=plate) (k:=48) (t:=pulse.take 12) (u:=rewind)
    s (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem commute (s : Tape) : rise (slot s)=slot (rise s) :=
  (riseSlot s).trans (slotRise s).symm

def schedule : List Bool → Tape → Tape
  | [],s => s
  | true::w,s => rise (schedule w s)
  | false::w,s => slot (schedule w s)

/-- Every permutation of a cut schedule requires exactly the same initial tape. -/
theorem same {v w : List Bool} (h : v.Perm w) (s : Tape) : schedule v s=schedule w s := by
  induction h with
  | nil => rfl
  | cons a _ ih => cases a <;> simp only [schedule,ih]
  | swap a b v =>
    cases a <;> cases b
    · rfl
    · exact commute _
    · exact (commute _).symm
    · rfl
  | trans _ _ ih ik => exact ih.trans ik

end Rule30.LampStop.Quint.Digit
