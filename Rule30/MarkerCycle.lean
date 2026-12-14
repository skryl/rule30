import Rule30.MarkerTurn
namespace Rule30.Marker
open Center.Masks

private def lanes := 0x278a167aed01204a85556f406188a14726d07580a823b4f404b58a05b1ed0ca6ca8453af406868a1b5f6d0f718a823e0f42e978a1a02ed08fc4a82db6f403288a135a6d0af40a85554f406a58a09f9ed0702ca8589af40c368a0cc76d03758a86140f431678a16daed07304a803d6f409d88a16526d0ca80a85b34f416f58a16d1ed04b6ca81bbaf406468a18bf6d0dc18a84760f43ad78a1aa2ed002c4a86b36f422e88a1dfa6d05c40a805d4f411e58a0cd9ed0a92ca8111af433768a12276d06258a843c0f426a78a063aed02c04a84056f400988a13326d0bf80a810b4f407358a0f71ed0206ca86e3af417068a1d9f6d00518a85ce0f41c178a07c2ed081c4a81ab6f405a88a049a6d04940a85254f419258a1139ed08a2ca86f9af40fb68a13876d04558a80a40f42ae78a0d1aed0e104a838d6f43e588a1c926d08c80a84634f43c758a1d91ed0856ca81abaf42ec68a0fff6d08a18a80e60f42d578a18e2ed0a0c4a83636f425688a10ba6d0f640a864d4f429658a1a99ed01f2ca8001af403f68a03e76d05c58a866c0f42c278a047aed0e204a85d56f412188a1a726d00580a85bb4f420b58a1bb1ed0ba6ca86d3af422868a015f6d08718a86be0f402978a1402ed07fc4a805b6f42f288a0d5a6d09f40a81d54f432a58a13f9ed0a02ca8609af410368a06c76d0c758a85940f415678a04daed08304a82bd6f425d88a18526d03a80a80334f41af58a18d1ed0db6ca813baf412468a06bf6d0ac18a86f60f40ed78a0ca2ed0d2c4a83336f41ee88a07fa6d08c40a81dd4f41de58a1ad9ed0f92ca8191af40f768a0c276d0d258a82bc0f402a78a183aed03c04a81856f43c988a0d326d02f80a838b4f40b358a0971ed0306ca8663af43b068a0f9f6d0f518a864e0f430178a0dc2ed051c4a802b6f439a88a0e9a6d03940a81a54f43d258a0f39ed01a2ca8479af413b68a11876d01558a81240f41ee78a0f1aed03104a860d6f422588a0e926d03c80a87e34f410758a1391ed0756ca862baf42ac68a09ff6d09a18a84660f409578a0ae2ed070c4a81e36f429688a1aba6d0e640a86cd4f43d658a0c99ed08f2ca8081af437f68a11e76d0cc58a83ec0f4
private def stream := 0xdcce70da73333366664e99a64e73a673939399999a766730d937339c369cccccd99993a669939ce99ce4e4e666669d99cc364dcce70da73333366664e99a64e73a673939399999a766730d937339c369cccccd99993a669939ce99ce4e4e666669d99cc364dcce70da73333366664e99a64e73a673939399999a766730d937339c369cccccd99993a669939ce99ce4e4e666669d99cc364dcce70da73333366664e99a64e73a673939399999a766730d937339c369cccccd99993a669939ce99ce4e4e666669d99cc364dcce70da73333366664e99a64e73a673939399999a766730d937339c369cccccd99993a669939ce99ce4e4e666669d99cc364
private def keep := repeatBlock 25 (2^23-1) 8

private def update (t u : Nat) :=
  let g := repeatBlock 25 ((stream >>> (2*t)) &&& 3) 8
  let z := ((u &&& keep) <<< 2) ||| g
  (u ^^^ (z ||| z >>> 1)) &&& keep

private def block : Nat → Nat
  | 0 => lanes
  | t+1 => update t (block t)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem check : block 1010=(lanes >>> 25) ||| (0x3ec0f4 <<< (25*255)) := by decide +kernel

private def index (q r j : Nat) := (9*(101-q)+j-r)%101

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem trace : ∀ q : Fin 101, ∀ r : Fin 10,
    stream.testBit (2*(10*q.val+r.val)) =
      RightMemory.col (index q.val r.val 3) r.val ∧
    stream.testBit (2*(10*q.val+r.val)+1) =
      RightMemory.col (index q.val r.val 4) r.val := by decide +kernel

private theorem pair (t : Nat) (ht : t<1010) :
    stream.testBit (2*t)=ghost t (-2) ∧ stream.testBit (2*t+1)=ghost t (-1) := by
  have e := trace ⟨t/10,by omega⟩ ⟨t%10,by omega⟩
  simp only [index,show 10*(t/10)+t%10=t by omega,←mod_col] at e
  rw [ghost,ghost,show t/10%101=t/10 by omega]
  exact e

private theorem kept (r i : Nat) (hr : r<256) (hi : i<25) :
    keep.testBit (25*r+i)=decide (i<23) := by
  rw [keep,repeat_bit,decide_eq_true (by omega : 25*r+i<25*2^8),Bool.true_and,
    Nat.testBit_two_pow_sub_one,show (25*r+i)%25=i by omega]

private def pack (t u : Nat) :=
  ((u &&& keep) <<< 2) ||| repeatBlock 25 ((stream >>> (2*t)) &&& 3) 8

private theorem pack_bit (t u r i : Nat) (hr : r<256) (hi : i<24) :
    (pack t u).testBit (25*r+i) =
      if i<2 then stream.testBit (2*t+i) else u.testBit (25*r+(i-2)) := by
  rw [pack,Nat.testBit_or,Nat.testBit_shiftLeft,repeat_bit,
    decide_eq_true (by omega : 25*r+i<25*2^8),Bool.true_and,show (25*r+i)%25=i by omega,
    Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight]
  have low : (3:Nat).testBit i=decide (i<2) :=
    Nat.testBit_two_pow_sub_one 2 i
  rw [low]
  by_cases small : i<2
  · rw [if_pos small,decide_eq_true small,Bool.and_true]
    by_cases at0 : r=0
    · rw [decide_eq_false (by omega : ¬2≤25*r+i)]
      simp
    rw [show 25*r+i-2=25*(r-1)+(i+23) by omega,kept _ _ (by omega) (by omega),
      decide_eq_false (by omega : ¬i+23<23)]
    simp
  rw [if_neg small,decide_eq_false small,decide_eq_true (by omega : 2≤25*r+i),
    show 25*r+i-2=25*r+(i-2) by omega,kept _ _ hr (by omega),
    decide_eq_true (by omega : i-2<23)]
  simp

private theorem initial : ∀ i : Fin 23, lanes.testBit i.val=(0x3ec0f4:Nat).testBit i.val :=
  by decide +kernel

set_option exponentiation.threshold 6500 in
private theorem rotation (r i : Nat) (hr : r<256) (hi : i<23) :
    (block 1010).testBit (25*r+i)=lanes.testBit (25*((r+1)%256)+i) := by
  rw [check,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases endp : r=255
  · rw [show 25*r+i-25*255=i by omega,decide_eq_true (by omega : 25*255≤25*r+i),
      show 25*((r+1)%256)+i=i by omega,Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (show lanes<2^6400 by decide +kernel)
          (Nat.pow_le_pow_right (by decide) (show 6400≤25+(25*r+i) by omega)))]
    simp only [Bool.true_and,Bool.false_or]
    exact (initial ⟨i,hi⟩).symm
  rw [decide_eq_false (by omega : ¬25*255≤25*r+i),Bool.false_and,Bool.or_false,
    show 25+(25*r+i)=25*((r+1)%256)+i by omega]

open Motion
private theorem loop_ghost (a t : Nat) (i : Int) : ghost (1010*a+t) i=ghost t i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 1010*(a+1)+t=1010*a+t+1010 by omega,ghost_repeat,ih]

private theorem one_block (v : Tape) (r a : Nat) (hr : r<256)
    (start : ∀ i : Nat, i<23 → train v (1010*a) i=lanes.testBit (25*r+i))
    (t : Nat) (ht : t≤1010) (i : Nat) (hi : i<23) :
    train v (1010*a+t) i=(block t).testBit (25*r+i) := by
  induction t generalizing i with
  | zero => exact start i hi
  | succ t ih =>
    have prior (j : Nat) (hj : j<24) :
        train v (1010*a+t) (↑j-2)=(pack t (block t)).testBit (25*r+j) := by
      rw [pack_bit _ _ _ _ hr hj]
      split
      · rename_i lt
        rw [train_ghost _ _ _ (by omega),loop_ghost]
        match j with
        | 0 => exact (pair t (by omega)).1.symm
        | 1 => exact (pair t (by omega)).2.symm
        | _+2 => omega
      rw [show (j:Int)-2=↑(j-2:Nat) by omega]
      exact ih (by omega) _ (by omega)
    rw [←Nat.add_assoc,train,if_neg (by omega : ¬(i:Int)<0),ih (by omega) _ hi,
      prior i (by omega),show (i:Int)-1=↑(i+1:Nat)-2 by omega,prior _ (by omega),block]
    change _ = (((block t) ^^^ ((pack t (block t)) ||| (pack t (block t) >>> 1))) &&&
      keep).testBit (25*r+i)
    rw [Nat.testBit_and,kept _ _ hr (by omega),decide_eq_true hi,Bool.and_true,
      Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      show 1+(25*r+i)=25*r+(i+1) by omega,localRule,Bool.or_comm]

theorem packet_phase (v : Tape) (a i : Nat) (hi : i<23) :
    train (packet v) (1010*a) i=lanes.testBit (25*(a%256)+i) := by
  induction a generalizing i with
  | zero =>
    rw [Nat.mul_zero,train,if_neg (by omega : ¬(i:Int)<0),
      show (i:Int).toNat=i by omega,packed _ _ hi,show 25*(0%256)+i=i by omega]
    exact (initial ⟨i,hi⟩).symm
  | succ a ih =>
    rw [Nat.mul_succ,one_block _ (a%256) _ (by omega) ih _ (by omega) _ hi,
      rotation _ _ (by omega) hi,show (a%256+1)%256=(a+1)%256 by omega]

def interval := 25856

theorem short_return {x y : Row} {k : Nat} {b : Bool} {v : Tape}
    (h : RightMemory.Ready y 0 b) (s : Same x y (launch k))
    (sync : interval∣k) (q : Payload x k 23 (packet v)) (i : Nat) (hi : i<23) :
    run x (10*k) (↑k-5-i)=packet v i := by
  have phase : k%101=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 101∣interval) sync)
  have e := transport h s phase q (10*k) (Nat.le_refl _) i (by omega) (by omega)
  rw [Cascade.frame,show launch k+↑(10*k:Nat)-↑i=↑k-5-i by unfold launch;omega] at e
  rw [e]
  obtain ⟨a,rfl⟩ := sync
  rw [show 10*(interval*a)=1010*(256*a) by unfold interval;omega,packet_phase _ _ _ hi,
    show 25*(256*a%256)+i=i by omega,packed _ _ hi]
  exact initial ⟨i,hi⟩

theorem Contact.short {x : Row} {k : Nat} {b : Bool} {v : Tape}
    (c : Contact x k b 0 v) (sync : interval∣k) :
    Capture (run x (10*k+20)) (k-8) (!b) 0 v := by
  obtain ⟨y,h,s⟩ := c.track
  exact capture h s (short_return h s sync c.loaded)

end Rule30.Marker
