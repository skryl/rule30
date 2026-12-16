import Rule30.CopperSkeinSignal

/-! A single cell five ticks into a swap or cycle distinguishes the third packet, with either polarity. The cone uses only eleven initial cells. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

def last (a : Bool) : Op := if a then .swap else .cycle

def test (a : Bool) (z : Nat) := key (last a) 0 (fun i => z.testBit i.toNat)

set_option maxHeartbeats 800000 in
theorem kernel (a : Bool) (s : State) (z : Nat) (h : Holds s z) :
    run (test a z) 5 0=(a ^^ decide (s=.third)) := by
  cases s <;> rw [Holds] at h
  · rcases h with e|e <;> rw [e] <;> cases a <;> decide +kernel
  · rw [h];cases a <;> decide +kernel
  rw [h];cases a <;> decide +kernel

theorem shifted (x : Row) (c : Int) (t : Nat) (i : Int) :
    run x t (c+i)=run (fun j => x (c+j)) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,step,show c+i-1=c+(i-1) by omega,show c+i+1=c+(i+1) by omega,
      ih,ih,ih,run,step]

theorem light {x : Row} {n : Nat} {s : State} {w : Tape} (a : Bool)
    (h : Packet x (front n (last a::w)) s) :
    run (load n (last a::w) x) 5 (atSite (front n (last a::w)))=(a ^^ decide (s=.third)) := by
  rw [decompose,cons]
  rw [cons] at h
  let c := atSite (front n w+3)
  let z := word x c 10
  rw [←kernel a s z h.read,show atSite (front n w+3)=c+0 by simp [c],shifted]
  apply light_cone
  intro i l r
  rw [fuse,if_neg (by dsimp [c,atSite,site];omega),test]
  rw [Int.add_zero,key,key]
  by_cases k : i< -↑(last a).size
  · rw [if_pos (show c+i<c-↑(last a).size by omega),if_pos (show i<0-↑(last a).size by omega),plate,plate,show c+i-c=i by omega]
    simp
  rw [if_neg (show ¬c+i<c-↑(last a).size by omega),if_neg (show ¬i<0-↑(last a).size by omega)]
  by_cases q : i<0
  · rw [if_pos (by omega),if_pos q,show c+i-(c-↑(last a).size)=i-(0-↑(last a).size) by omega]
  rw [if_neg (by omega),if_neg q,show z.testBit i.toNat=x (c+↑i.toNat)
    from Center.word_bit _ _ (by omega),show (i.toNat:Int)=i by omega]

end Rule30.Copper.Twill
