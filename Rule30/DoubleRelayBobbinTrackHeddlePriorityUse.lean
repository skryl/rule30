import Rule30.DoubleRelayBobbinTrackHeddlePriorityResult

/-! A single live replacement at each of the four generated inputs. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Priority
open Packet
open Center.Reverse (word short)
set_option Elab.async false

private def raw (b : Bool) (u : Bool) (k : Nat) :=
  code b%64 + 64*u.toNat + 128*(code b/128) + 256*k

private theorem check : ∀b u : Bool,∀k : Fin 16,
    (Link.next (raw b u k.val)).testBit 0= !u ∧
    ∀ i : Fin 12, (raw b u k.val).testBit i.val =
      if i.val=6 then u else if i.val<8 then (code b).testBit i.val else k.val.testBit (i.val-8) := by
  decide +kernel

/-- The entire exterior, including the four subsequent sites of the
local calculation, is left free. -/
theorem control {x : Row} {b : Bool} (h : Ready x)
    (g : Has x 2 8 (code b)) (u : Bool) :
    run (Settle.put x 8 u) 11 2= !u := by
  have r : Ready (Settle.put x 8 u) :=
    h.replace (fun i l => by rw [Settle.put,if_neg (by omega)])
  let z := word x 10 4
  have a := check b u ⟨z,short ..⟩
  have p : Has (Settle.put x 8 u) 2 12 (raw b u z) := by
    intro i l
    have w := a.2 ⟨i,l⟩
    dsimp only at w
    rw [w,Settle.put]
    by_cases e : i=6
    · rw [if_pos e,if_pos (by omega)]
    rw [if_neg e,if_neg (show (2+(↑i:Int))≠8 by omega)]
    by_cases d : i<8
    · rw [if_pos d,g i d]
    rw [if_neg d]
    exact (Center.word_bit x 10 (show i-8<4 by omega)).trans
      (congrArg x (by omega))
  exact (Link.advance r (n:=1) p 0 (by decide)).symm.trans a.1

theorem use (east : Row) {v : Data} {j : Fin 4} (g : Live v j) (u : Bool) :
    run (Settle.put (meeting east v j) 8 u) 11 2= !u :=
  control ((ready east v).returning _) (received east v j g) u

theorem edit (east : Row) {v : Data} {j : Fin 4} (g : Live v j) :
    run (Settle.put (meeting east v j) 8 (!v j)) 11 2 ≠
      run (board east v) (11*(turn j+1)) 2 := by
  rw [use _ g,test _ g]
  cases v j <;> decide

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Priority
