import Rule30.QuickLibraryQueue

/-!
The two inputs occupy single sites 21 and 23. The pattern is
the stationary WatchBanks header with one seven-site prefix.
-/
namespace Rule30.Quick.Seven.Library
open Decade (Rail packed)

def raw (a b : Bool) := 0x1060932 ||| (a.toNat <<< 20) ||| (b.toNat <<< 22)
def payload (a b : Bool) (x : Nat) := raw a b ||| (x <<< 68)
def loadCmd (d : Nat) : Decade.Pair := (decide (d%4≠0),false)
def load := Wire.of 41 loadCmd
def witness (a b : Bool) := if a then (if b then 11 else 8) else (if b then 10 else 0)

theorem low (a b : Bool) (x : Nat) : Agree (payload a b x) (raw a b) 68 := by
  intro i l
  simp [payload,Nat.testBit_or,Nat.testBit_shiftLeft,show ¬68≤i by omega]

abbrev Starts (a b : Bool) :=
  (∀ d : Fin 41, Decade.Matches (loadCmd d.val) (Decade.word (raw a b) loadCmd d.val) ∧
    Decade.word (raw a b) loadCmd d.val%32≠16) ∧
  witness a b<(slot (!a) b).count ∧
  Decade.word (raw a b) loadCmd 41%2^(slot (!a) b).width=(slot (!a) b).get (witness a b)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem checked : ∀ a b : Bool, Starts a b := by
  decide +kernel

theorem loaded (a b : Bool) (x : Nat) (r : Rail) :
    let z := packed (load.machine.run r) (payload a b x)
    Quiet z 41 ∧ ∃ y, Fits y (slot (!a) b) ∧ run z 41=packed r y := by
  have y := low a b x
  obtain ⟨p,w,c⟩ := checked a b
  have k (t : Nat) (l : t<41) : Agree (Decade.word (payload a b x) loadCmd t)
      (Decade.word (raw a b) loadCmd t) 5 :=
    Decade.agree loadCmd (fun i m => y i (by omega))
  have h : Decade.Accepts (payload a b x) loadCmd 41 := by
    intro t l
    rw [Decade.Matches,k t l 0 (by decide)]
    exact (p ⟨t,l⟩).1
  simp only [load,Wire.of,Mixer.scan]
  refine ⟨?_,_,⟨⟨_,w⟩,?_⟩,h.final r⟩
  · intro d l
    change ¬(Mixer.mark false).fires (run (Decade.start r loadCmd 41 (payload a b x)) d)
    rw [h.run _ _ (by omega),Mixer.fires]
    change Decade.word (payload a b x) loadCmd d%2^5≠16
    rw [Twenty.equal_mod (k d l)]
    exact (p ⟨d,l⟩).2
  · have m : (slot (!a) b).width≤27 := by cases a <;> cases b <;> decide
    exact (Twenty.equal_mod (Decade.agree (t:=41) loadCmd (fun i l => y i (by omega)))).trans c

private theorem small : ∀ a b : Bool, raw a b<2^25 := by decide

theorem suffix (r : Rail) (a b : Bool) (x j : Nat) :
    packed r (payload a b x) (69+↑j)=x.testBit j := by
  rw [show (69:Int)+↑j=1+↑(68+j:Nat) by omega,Decade.east,
    payload,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (small a b)
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 25≤68+j)))]
  simp [show 68+j-68=j by omega]

theorem literal (r : Rail) (a b : Bool) (x : Nat) (i : Int) :
    packed r (payload a b x) i=if i=21 then a else if i=23 then b
      else packed r (payload false false x) i := by
  by_cases e : i≤0
  · simp [Decade.packed,e,show i≠21 by omega,show i≠23 by omega]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  by_cases h : j<25
  · have d := (show ∀ a b : Bool, ∀ k : Fin 25,
      (raw a b).testBit k.val=if (1:Int)+↑k.val=21 then a
      else if (1:Int)+↑k.val=23 then b else (raw false false).testBit k.val by
        decide +kernel) a b ⟨j,h⟩
    rw [Decade.east,low _ _ _ _ (by omega),Decade.east,low _ _ _ _ (by omega)]
    exact d
  simp only [if_neg (show (1:Int)+↑j≠21 by omega),if_neg (show (1:Int)+↑j≠23 by omega),
    Decade.east,payload,Nat.testBit_or,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small a b)
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt h))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small false false)
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt h)))]

end Rule30.Quick.Seven.Library
