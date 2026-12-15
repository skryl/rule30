import Rule30.CompassBellApertureSevenSoundPortClashEast

/-! The meeting row. The whole western half has returned to the
background when the western flag arrives. Through any earlier
test the incoming raw data are unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

def bits (a b : Bool) := word b ^^^ (if a then 0x60 else 0)

variable {m n j t : Nat}
theorem covered (l : m≤n) (h : t≤date m) :
    West (run (row m n) t) (run (west m) t) (pin m+↑t) := by
  induction t with
  | zero =>
    exact fun i e => (sides m n).1 _ (by unfold pin date at e;omega)
  | succ t ih =>
    have u : West (run (row m n) t) (run (west m) t) (pin m+↑t+2) := by
      intro i hi
      by_cases b : i≤pin m+↑t
      · exact ih (by omega) i b
      rw [(flight m n t).2 i (by omega),(westFlight m t).2 i (by omega),margin l h i hi]
    exact (u.move 1).trim (by omega)

theorem joined (l : m≤n) (g : t≤date m) :
    West (run (row m n) t) (run (west m) t) 0 := by
  intro i hi
  by_cases e : i≤pin m+↑t
  · exact covered l g i e
  rw [(flight m n t).2 i (by omega),(westFlight m t).2 i (by omega)]
  exact Meet.baseWest (Meet.steady (by unfold date at g;unfold Meet.contact;omega)) _ hi

theorem split (l : m≤n) :
    run (row m n) (date m)=mask (run (Meet.east n) (date m)) := by
  have c : West (run (Meet.east n) (date m)) (run Compare.base (date m)) 7 := by
    have e := Meet.steady (t:=date m) (n:=n) (by unfold date Meet.contact;omega)
    have u : Has (run Compare.base (date m)) (lane 0+1) 7 0x16 := by
      apply Meet.standard _ _ (by decide)
      simp only [ground,field,show (date m+12)%13=10 by unfold date;omega]
      decide +kernel
    have f : Has (run (Meet.east n) (date m)) (lane 0+1) 7 0x16 :=
      (frame l).replace (by decide) (by cases decide (m=n) <;> decide +kernel)
    exact (Meet.ordinary e f u rfl).trim (by unfold lane;omega)
  funext i
  by_cases h : i≤7
  · rw [covered l (Nat.le_refl _) _ (by unfold pin;omega),target]
    by_cases a : i=6
    · rw [a,six,six,c _ (by decide)]
    by_cases g : i=7
    · rw [g,seven,seven,c _ (by decide)]
    rw [outside a g,outside a g,c _ h]
  rw [(flight m n _).2 i (by unfold pin;omega),outside (by omega) (by omega)]

theorem restored (h : m≤n) :
    Lower (run (row m n) (date m)) 0 (date m) := by
  intro i
  rw [split h,outside (by omega) (by omega)]
  exact Meet.steady (by unfold date Meet.contact;omega) _

theorem snapshot (l : j≤m) (h : j≤n) :
    Has (run (row m n) (date j)) 1 24 (bits (decide (j=m)) (decide (j=n))) := by
  have f := frame h
  rcases Nat.eq_or_lt_of_le l with rfl|g
  · rw [split h,decide_eq_true rfl]
    have s : ∀b,∀i : Fin 24,(bits true b).testBit i.val=
        if i.val=5 ∨ i.val=6 then !(word b).testBit i.val else (word b).testBit i.val :=
      by decide +kernel
    intro i hi
    have e := s (decide (j=n)) ⟨i,hi⟩
    dsimp only at e
    rw [e,f _ hi]
    by_cases a : i=5
    · subst i;rw [if_pos (by omega),show (1:Int)+↑(5:Nat)=6 by rfl,six]
    by_cases b : i=6
    · subst i;rw [if_pos (by omega),show (1:Int)+↑(6:Nat)=7 by rfl,seven]
    rw [if_neg (by omega),outside (by omega) (by omega)]
  rw [decide_eq_false (Nat.ne_of_lt g),bits,if_neg (by decide),Nat.xor_zero]
  intro i hi
  rw [(flight m n _).2 _ (by unfold pin date;omega)]
  exact f _ hi

theorem prelude (h : j≤m) (l : j≤n) (i : Int) (a : -20≤i) (b : i≤0) :
    run (row m n) (date j) i=Compare.base (i-41*11) := by
  have e : run Compare.base (date j) i=Compare.base (i-41*11) := by
    rw [Meet.aligned,show date j%13=11 by unfold date;omega];rfl
  rcases Nat.eq_or_lt_of_le h with rfl|f
  · rw [joined l (Nat.le_refl _) i b,target,outside (by omega) (by omega),e]
  rw [(flight m n _).2 _ (by unfold pin date;omega),
    Meet.baseWest (Meet.steady (by unfold date Meet.contact;omega)) _ b,e]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
