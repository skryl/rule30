import Rule30.CouplerBeatResult

/-! Once the control drops, the same active interface reappears
ten sites farther west after 25 ticks, for every eastern continuation. -/
namespace Rule30.Coupler.Beat
open Center.Reverse (word short crop)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y : Row} {a b p i : Int} {n k m t : Nat}

def offset (t : Nat) : Int := -((2*t/5 : Nat):Int)

def track : Nat → Nat
  | 0 => 0x8000800080008
  | 1 => 0x1010001010000010
  | 2 => 0x8000808000808080
  | 3 => 0x2000200020002
  | 4 => 0x404000404000004
  | 5 => 0x4000400000404000
  | 6 => 0x8000800080008
  | 7 => 0x2020002020000020
  | 8 => 0x200020002000200
  | 9 => 0x8000800080008000
  | 10 => 0x200000002
  | 11 => 0x8000800000008
  | 12 => 0x10001010000010
  | 13 => 0x1000100010001000
  | 14 => 0x40004000400040
  | 15 => 0x20002000200000
  | 16 => 0x1010000000100000
  | 17 => 0x80000000800080
  | 18 => 0x200020000
  | 19 => 0x808000008000000
  | 20 => 0x200000000020000
  | 21 => 0x800000008008000
  | 22 => 0x1010000010100
  | 23 => 0x202000002000000
  | 24 => 0x800008008000
  | 25 => 0x800080008
  | _ => 0

def Carriage (x : Row) (a : Int) (t : Nat) :=
  (∀i<a+offset t,run x t i=clock a t i) ∧
  (track t).testBit (word (run x t) (a+offset t) 6)=true

theorem board (h : Ready x a) (l : x (a+3)=false) : Carriage x a 0 := by
  refine ⟨fun i d => (h i (by unfold offset at d;omega)).trans (by simp [clock]),?_⟩
  have q : ∀v : Fin 64,
      v.val.testBit 0=bit 0 → v.val.testBit 1=bit 1 →
      v.val.testBit 2=bit 2 → v.val.testBit 3=false →
      (track 0).testBit v.val=true := by decide +kernel
  have r := q ⟨word x (a+offset 0) 6,short ..⟩
  dsimp only at r
  rw [word_bit _ _ (show 0<6 by decide),word_bit _ _ (show 1<6 by decide),
    word_bit _ _ (show 2<6 by decide),word_bit _ _ (show 3<6 by decide),
    show a+offset 0+↑(3:Nat)=a+3 by simp [offset],l,
    h _ (by unfold offset;omega),h _ (by unfold offset;omega),h _ (by unfold offset;omega)] at r
  exact r (by congr 1;unfold offset;omega) (by congr 1;unfold offset;omega)
    (by congr 1;unfold offset;omega) rfl

set_option maxHeartbeats 6500000 in
theorem trackChecked : ∀j : Fin 25,∀w : Fin 128,
    (track j.val).testBit (w.val%64)=true →
    let p := offset j.val+10*(j.val:Int)
    if offset (j.val+1)=offset j.val then
      w.val.testBit 0=bit p ∧
      (track (j.val+1)).testBit (driven w.val (bit (p-1))%64)=true
    else
      (track (j.val+1)).testBit
        (driven ((bit (p-1)).toNat+2*(w.val%64)) (bit (p-2))%64)=true :=
  by decide +kernel

theorem move (h : Carriage x a t) (l : t<25) : Carriage x a (t+1) := by
  have v := trackChecked ⟨t,l⟩ ⟨word (run x t) (a+offset t) 7,short ..⟩
    (by dsimp only;rw [show (64:Nat)=2^6 from rfl,crop];exact h.2)
  dsimp only at v
  have w : run x t (a+offset t-1)=bit (offset t+10*↑t-1) := by
    rw [h.1 _ (by omega),clock];congr 1;omega
  by_cases e : offset (t+1)=offset t
  · rw [if_pos e] at v
    have b : run x t (a+offset t)=clock a t (a+offset t) := by
      rw [clock,show a+offset t-a=offset t by omega]
      simpa only [word_bit _ _ (show 0<7 by decide),Int.natCast_zero,Int.add_zero] using v.1
    rw [Carriage,e]
    constructor
    · intro i d
      rw [run,←next,step,step,h.1 _ (by omega),h.1 _ d]
      by_cases r : i+1=a+offset t
      · rw [r,b]
      rw [h.1 _ (by omega)]
    rw [run,show a+offset t=a+offset t-1+1 by omega,Center.Masks.word_next,w,
      show a+offset t-1+1=a+offset t by omega]
    exact v.2
  rw [if_neg e,show (64:Nat)=2^6 from rfl,crop] at v
  have s : a+offset (t+1)=a+offset t-1 := by unfold offset at e ⊢;omega
  rw [Carriage,s]
  constructor
  · intro i d
    rw [run,←next,step,step,h.1 _ (by omega),h.1 _ (by omega),h.1 _ (by omega)]
  rw [run,show a+offset t-1=a+offset t-2+1 by omega,Center.Masks.word_next,
    h.1 _ (by omega),clock,show a+offset t-2-a+10*↑t=offset t+10*↑t-2 by omega,
    show a+offset t-2+1=a+offset t-1 by omega,word,w,
    show a+offset t-1+1=a+offset t by omega]
  exact v

theorem carry (h : Ready x a) (l : x (a+3)=false) (e : t≤25) : Carriage x a t := by
  induction t with
  | zero => exact board h l
  | succ t ih => exact move (ih (by omega)) e

end Rule30.Coupler.Beat
