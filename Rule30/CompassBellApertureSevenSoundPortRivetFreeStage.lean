import Rule30.CompassBellApertureSevenSoundPortRivetFree

/-! Seven-cell reachability through tick 20, then the six-tick return
for each quiet comparison. All 128 patterns are checked directly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Free

def front : Nat → Nat
  | 0 => 0x55555555555555555555555555555555
  | 1 => 0xd9c958c9994858c9c9c91848994858c9
  | 2 => 0x15942593138525971516218513852597
  | 3 => 0x6753e1d66691e5c6c34764906491a5c6
  | 4 => 0xa79505546695655587c5241566956555
  | 5 => 0xe6d7c4566695e457c6c364146695e453
  | 6 => 0xc6d5c4564695c417c6c544154695c417
  | 7 => 0xc6c7c4464685c447c6c744054685c447
  | 8 => 0x46474446460544474647440546054447
  | 9 => 0x46464446460444464646440446044446
  | 10 => 0x44444444440444444444440444044444
  | 11 => 0x44440444440404444440040444040444
  | 12 => 0x44400444440404444440040444040444
  | 13 => 0x44400444440404444440040404040444
  | 14 => 0x44400440440404444440040004040444
  | 15 => 0x88000880880808888800080008080888
  | 16 => 0x11000110110001111100010001000111
  | 17 => 0x10005001100050414000100010005041
  | 18 => 0x840482008404860002008400840486
  | 19 => 0x45410144440101444145040044010144
  | 20 => 0x11000888910818880980180891081888
  | _ => 0

def back : Nat → Nat
  | 20 => 0x10000000100010000000100010001000
  | 21 => 0x400040004000400000004000400040
  | 22 => 0x4040400000404000404000000040400
  | 23 => 0x44000000440004004000040044000400
  | 24 => 0x8000808080008080000080808000808
  | 25 => 0x2200220020002200020020002000220
  | 26 => 0x40005000401050001000400040105000
  | _ => 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem start : ∀i : Fin 9, Valid (front i.val) (front (i.val+1))
    (card true true i.val) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem finish : ∀i : Fin 11, Valid (front (9+i.val)) (front (9+i.val+1))
    (card true true (9+i.val)) := by decide +kernel

theorem approach : ∀i : Fin 20, Valid (front i.val) (front (i.val+1))
    (card true true i.val) := by
  rintro ⟨i,hi⟩
  by_cases a : i<9
  · exact start ⟨i,a⟩
  obtain ⟨j,rfl⟩ : ∃j:Nat, i=9+j := ⟨i-9,by omega⟩
  exact finish ⟨j,by omega⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem recover : ∀i : Fin 6, Valid (back (20+i.val)) (back (20+i.val+1))
    (card true true (20+i.val)) := by decide +kernel

theorem masks : ∀z : Fin 128,
    (z.val.testBit 0=false → (front 0).testBit z.val=true) ∧
    ((front 20).testBit z.val=true → pair z.val=false → (back 20).testBit z.val=true) ∧
    ((back 26).testBit z.val=true → z.val.testBit 0=false) := by decide +kernel

variable {x : Row}

theorem arriving (h : Entry x) {t : Nat} (l : t≤20) :
    Aligned (run x t) (wave Loop.high) t ∧ Holds (run x t) (front t) := by
  have g : Holds x (front 0) := (masks ⟨_,bound x⟩).1 ((record x 0 (by decide)).trans h.2)
  have v : ∀i, 0≤i → i<0+t → Valid (front i) (front (i+1)) (wave Loop.high i) := by
    intro i _ hi
    rw [localCard _ (by omega)]
    exact approach ⟨i,by omega⟩
  simpa only [Nat.zero_add] using span front t h.1 g v

theorem closing (h : Entry x) (q : ask (run x 20)=false)
    {u : Nat} (c : u≤6) :
    Aligned (run x (20+u)) (wave Loop.high) (20+u) ∧
      Holds (run x (20+u)) (back (20+u)) := by
  obtain ⟨e,l⟩ := arriving h (show 20≤20 by decide)
  have g : Holds (run x 20) (back 20) :=
    (masks ⟨_,bound (run x 20)⟩).2.1 l ((sample _).trans q)
  have v : ∀i, 20≤i → i<20+u → Valid (back i) (back (i+1)) (wave Loop.high i) := by
    intro i lo hi
    rw [localCard _ (by omega)]
    obtain ⟨j,rfl⟩ : ∃ j:Nat, i=20+j := ⟨i-20,by omega⟩
    exact recover ⟨j,by omega⟩
  rw [run_add]
  exact span back u e g v

theorem returning (h : Entry x) (q : ask (run x 20)=false) : Entry (run x 26) := by
  obtain ⟨a,b⟩ := closing h q (show 6≤6 by decide)
  exact ⟨a.change (fun i=>by rw [Nat.zero_add,resume];rfl),
    (record _ 0 (by decide)).symm.trans ((masks ⟨_,bound (run x 26)⟩).2.2 b)⟩

end Free

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
