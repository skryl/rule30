import Rule30.CouplerFlute

/-! A six-cell forward check. Each tick permits either value at the
exterior, independently. A fresh five-bit operand is read every round. -/
namespace Rule30.Coupler.Flute
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v : Nat}

def level (w : Nat) : Nat :=
  if w.testBit 0 then 0
  else if w%8=0 then 1
  else if w%8=4 then 3
  else if w%8=6 ∧ 8≤w then 4
  else 2

def note : Nat → Nat
  | 0 => 0x7000
  | 1 => 0x7002
  | 2 => 0x700a
  | 3 => 0x702a
  | _ => 0x70aa

def operand (x : Row) (a : Int) := word x (a+1) 5
def count (x : Row) (a : Int) := level (operand x a)

def sheet : Nat → Nat
  | 0 => 0x10001000100000000100010001000100001000100010101000010001000100014444444444444444
  | 1 => 0x80000000802000200020002000808080000080800002020002020000024444044444040444
  | 2 => 0x1000100000001000010001000100010000100010001000100044004040040044440044444040444
  | 3 => 0x20002000200020008080800000808000020200020200000200440444400404404440044444040444
  | 4 => 0x100010001000100001000100010001000440040400400444400404440404044440044444040444
  | 5 => 0x80808000008080000202000202000002004404444004044044400444440404444440044444040444
  | 6 => 0x10001000100010004400404004004444004044404040444400444440404444440044444040444
  | 7 => 0x2020002020000020044044440040440444004444404044444400444440404444440044444040444
  | 8 => 0x44004040040044440040444040404444004444404044444400444440404444440044444040444
  | 9 => 0x440444400404404440044444040444444004444404044444400444440404444440044444040444
  | 10 => 0x44400404440404044440044444040444444004444404044444400444440404444440044444040444
  | 11 => 0x44400444440404444440044444040444444004444404044444400444440404444440044444040444
  | 12 => 0x88800888880808888880088888080888888008888808088888800888880808888880088888080888
  | 13 => 0x22200222220202222220022222020222222002222202022222200222220202222220022222020222
  | 14 => 0xa808a0288820a028a808a0288820a028a808a0288820a028a808a0288820a028a808a0288820a028
  | 15 => 0x10111111101111111011111110111111101111111011111110111111101111111011111110111111
  | 16 => 0x51415041114040415141504111404041514150411140404151415041114040415141504111404041
  | _ => 0

def allowed (k t w : Nat) := (sheet t).testBit (64*k+w)
def Band (x : Row) (a : Int) (t : Nat) :=
  (∀i<a,run x t i=clock a t i) ∧ allowed (count x a) t (word (run x t) a 6)=true

theorem countBound (x : Row) (a : Int) : count x a<5 := by
  unfold count level
  repeat' first | split | decide

theorem initial (h : Ready x a) : Band x a 0 := by
  have b : x a=false := by rw [h _ (by omega),Int.sub_self];rfl
  have q : ∀w : Fin 64,w.val.testBit 0=false →
      allowed (level (w.val/2)) 0 w.val=true := by decide +kernel
  have r := q ⟨word x a 6,short ..⟩
  dsimp only at r
  rw [tail,word_bit _ _ (show 0<6 by decide),Int.natCast_zero,Int.add_zero,b] at r
  exact ⟨fun i l => h i (by omega),r rfl⟩

set_option maxHeartbeats 7500000 in
theorem readings : ∀k : Fin 5,∀t : Fin 17,∀w : Fin 64,
    allowed k.val t.val w.val=true →
      w.val.testBit 0=(note k.val).testBit t.val ∧
      localRule (bit t.val (-2)) (bit t.val (-1)) (w.val.testBit 0)=bit (t.val+1) (-1) :=
  by decide +kernel

set_option maxHeartbeats 10500000 in
theorem closed : ∀k : Fin 5,∀t : Fin 16,∀w : Fin 128,
    allowed k.val t.val (w.val%64)=true →
      allowed k.val (t.val+1) (driven w.val (driver.testBit t.val)%64)=true :=
  by decide +kernel

theorem sound (h : Band x a t) (l : t≤16) :
    run x t a=(note (count x a)).testBit t ∧
      localRule (bit t (-2)) (bit t (-1)) (run x t a)=bit (t+1) (-1) := by
  have q := readings ⟨_,countBound x a⟩ ⟨t,by omega⟩
    ⟨word (run x t) a 6,short ..⟩ h.2
  dsimp only at q
  rwa [word_bit _ _ (show 0<6 by decide),Int.natCast_zero,Int.add_zero] at q

theorem advance (h : Band x a t) (l : t<16) : Band x a (t+1) := by
  constructor
  · intro i d
    by_cases b : i=a-1
    · rw [b,run,step,h.1 _ (by omega),h.1 _ (by omega),clock,clock,clock,
        show a-1-1-a=(-2:Int) by omega,show a-1-a=(-1:Int) by omega,show a-1+1=a by omega]
      exact (sound h (by omega)).2
    rw [run,←next,step,step,h.1 _ (by omega),h.1 _ d,h.1 _ (by omega)]
  have q := closed ⟨_,countBound x a⟩ ⟨t,l⟩ ⟨word (run x t) a 7,short ..⟩
    (by dsimp only;rw [show (64:Nat)=2^6 from rfl,crop];exact h.2)
  rw [run,show a=a-1+1 by omega,Center.Masks.word_next,h.1 _ (by omega),drive,
    Nat.mod_eq_of_lt l,show a-1+1=a by omega]
  exact q

theorem reached (h : Ready x a) (l : t≤16) : Band x a t := by
  induction t with
  | zero => exact initial h
  | succ t ih => exact advance (ih (by omega)) l

end Rule30.Coupler.Flute
