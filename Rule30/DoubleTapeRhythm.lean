import Rule30.DoubleTapeRhythmTable

/-! Fixed coordinates. Only nine cells are installed above the
period-143 left half. Every eleven ticks all nine and the entire
lower half-line are restored. The next five raw cells stay free. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
open Queue.Flare Lanes
open Center (word_bit)
open Center.Reverse (word short)
open Rule30.Plan.Packed (ones_bit)
set_option Elab.async false

def Core (x : Row) (a : Int) := Base x a 56 ∧ Fits x a 9 302

def mount (upper : Row) (a : Int) : Row := fun i =>
  if i<a then Queue.Flare.bit (56+(i-a)) else
  if i<a+9 then (302:Nat).testBit (i-a).toNat else upper i

def state (x : Row) (a : Int) := word x (a+9) 5
def data (x : Row) (a : Int) := select (x (a+9)) (x (a+10)) (x (a+11))

theorem mount.ready (upper : Row) (a : Int) : Core (mount upper a) a := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i hi
  rw [mount,if_neg (by omega),if_pos (by omega),show (a+i-a).toNat=i by omega]

theorem mount.high (upper : Row) (a i : Int) (hi : a+9≤i) : mount upper a i=upper i := by
  rw [mount,if_neg (by omega),if_neg (by omega)]

variable {x y : Row} {a : Int}

theorem Core.copy (h : Core x a) (e : ∀ i<a+9, y i=x i) : Core y a :=
  ⟨fun i hi => (e i (by omega)).trans (h.1 i hi),
   fun i hi => (e _ (by omega)).trans (h.2 i hi)⟩

theorem state.small (x : Row) (a : Int) : state x a<32 := short ..

theorem state.data (x : Row) (a : Int) : selected (state x a)=Rhythm.data x a := by
  rw [Rhythm.data,selected,state,word_bit _ _ (by decide),word_bit _ _ (by decide),
    word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero,
    show a+9+↑(1:Nat)=a+10 by omega,show a+9+↑(2:Nat)=a+11 by omega]

private def shieldAt : Nat → Nat
  | 0 => 0x4000
  | 1 => 0x8
  | 2 | 3 | 4 => 0x2020
  | 5 => 0x1010
  | 6 => 0x4040
  | 7 => 0x808
  | 8 => 0x1110
  | 9 => 0xa080
  | 10 => 0x222
  | _ => 0x5414

private theorem checked (t : Fin 11) :
    Queue.Flare.Valid (56+39*↑t.val) false 4 (shieldAt t.val) (shieldAt (t.val+1)) := by
  decide +revert +kernel

private theorem path (h : Core x a) (t : Nat) (hi : t≤11) :
    Band (run x t) a (56+39*t) 4 (shieldAt t) := by
  induction t with
  | zero =>
    have low : word x a 4=14 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases lt : i<4
      · have table (j : Fin 4) : (302:Nat).testBit j.val=(14:Nat).testBit j.val := by
          decide +revert +kernel
        rw [word_bit _ _ lt,h.2 i (by omega)]
        exact table ⟨i,lt⟩
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
        (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 14<2^4 by decide)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact ⟨h.1,by rw [run,low];decide⟩
  | succ t ih =>
    have v := (ih (by omega)).next (checked ⟨t,by omega⟩)
    rw [show back false=0 by rfl,Int.sub_zero,Int.sub_zero,
      show (56:Int)+39*t+39=56+39*↑(t+1:Nat) by omega] at v
    exact v

private theorem initial (h : Core x a) :
    Fits x (a-11) 25 (618976 ||| (state x a <<< 20)) := by
  have low : Fits x (a-11) 11 480 := by
    have table (i : Fin 11) : Queue.Flare.bit (45+i.val)=(480:Nat).testBit i.val := by
      decide +revert +kernel
    intro i hi
    rw [h.1 _ (by omega),show 56+(a-11+i-a)=45+i by omega]
    exact table ⟨i,hi⟩
  have mid : Fits x (a-11+↑(11:Nat)) 9 302 := by
    rw [show a-11+↑(11:Nat)=a by omega]
    exact h.2
  have top : Fits x (a-11+↑(20:Nat)) 5 (state x a) := by
    rw [show a-11+↑(20:Nat)=a+9 by omega]
    exact fun _ hi => (word_bit _ _ hi).symm
  exact (low.join mid (by decide)).join top (by decide)

theorem Core.view (h : Core x a) :
    ∃ m<2048, View x (a-11) m (seed (state x a)) 36 := by
  let m := word x (a+14) 11
  have hm : m<2048 := short ..
  have top : Fits x (a-11+25) 11 m := by
    rw [show a-11+25=a+14 by omega]
    exact fun _ hi => (word_bit _ _ hi).symm
  exact ⟨m,hm,Lanes.start hm (initial h) top⟩

theorem Core.cycle (h : Core x a) :
    Core (run x 11) a ∧ (successors (state x a)).testBit (state (run x 11) a)=true := by
  obtain ⟨m,hm,input⟩ := h.view
  have z := View.after (t:=11) (n:=14) input
  rw [show a-11+↑(11:Nat)=a by omega] at z
  have r : View (run x 11) a m (result (state x a)) 14 := z
  obtain ⟨low,high⟩ := parallel ⟨state x a,state.small ..⟩
  dsimp only at low high
  refine ⟨⟨(path h 11 (by decide)).1.phase (by decide),?_⟩,?_⟩
  · intro i hi
    rw [←r _ (by omega),←Nat.zero_add i,←block_bit hm (show i<9 from hi),low,
      solid_bit hm hi,Nat.zero_add]
  have u := congrArg (fun q => Nat.testBit q m) high
  have e (i : Nat) (hi : i<5) :
      Rule30.Plan.Packed.bit 2048 (block (result (state x a)) 9 5) i m =
        (state (run x 11) a).testBit i := by
    rw [block_bit hm hi,r _ (by omega),state,word_bit _ _ hi,
      show a+↑(9+i:Nat)=a+9+i by omega]
  dsimp only at u
  rw [accepts_bit hm _ e,Nat.mod_eq_of_lt (state.small ..),
    ones_bit,decide_eq_true hm] at u
  exact u

theorem Core.hold (h : Core x a) (k : Nat) : Core (run x (11*k)) a := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Nat.mul_succ,run_add];exact ih.cycle.1

theorem Core.lower (h : Core x a) (t : Nat) :
    Base (run x t) a (56+39*↑t) := by
  have v := (path (h.hold (t/11)) (t%11) (by omega)).1
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at v
  exact v.phase (by omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
