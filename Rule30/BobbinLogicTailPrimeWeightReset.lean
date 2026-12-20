import Rule30.BobbinLogicTailPrimeWeight

/-! Equal-time unconditional reset for all five states, preserving the count. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048


namespace Weight
variable {x s : Tape} {n i : Nat} {a : Fin 5}

def clear : List Tile := [0,0,0,0,1,0,1,0,2,1,0]
private def routeclear0 : List Hop := [
    ⟨1,[],digits "200121202"⟩,
    ⟨1,[],digits "2020202"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨0,[],digits "20021220002"⟩,
    ⟨1,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨1,[],digits "2002020001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨2,[(14,digits "22120121220122222021")],digits "200212121"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200212"⟩]

private theorem goodclear0 :
    valid (digits "20020200212") (pattern 0) clear routeclear0=true := by
  decide +kernel

private def routeclear1 : List Hop := [
    ⟨1,[],digits "20020202"⟩,
    ⟨1,[],digits "202122"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨0,[],digits "20021220002"⟩,
    ⟨1,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨1,[],digits "2002020001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨2,[(14,digits "22120121220122222021")],digits "200212121"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200212"⟩]

private theorem goodclear1 :
    valid (digits "20020200212") (pattern 1) clear routeclear1=true := by
  decide +kernel

private def routeclear2 : List Hop := [
    ⟨0,[],digits "2002122012212002"⟩,
    ⟨1,[],digits "20021220021221"⟩,
    ⟨1,[],digits "20020200020"⟩,
    ⟨1,[],digits "2021212201"⟩,
    ⟨1,[],digits "200212212121"⟩,
    ⟨1,[],digits "2002020021"⟩,
    ⟨1,[],digits "200202001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨2,[(14,digits "22120121220122222021")],digits "200212121"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200212"⟩]

private theorem goodclear2 :
    valid (digits "20020200212") (pattern 2) clear routeclear2=true := by
  decide +kernel

private def routeclear3 : List Hop := [
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨1,[],digits "2002020001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨1,[],digits "20021222120"⟩,
    ⟨1,[],digits "200202020"⟩,
    ⟨2,[(14,digits "22120121220122021202")],digits "20012202"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200212"⟩]

private theorem goodclear3 :
    valid (digits "20020200212") (pattern 3) clear routeclear3=true := by
  decide +kernel

private def routeclear4 : List Hop := [
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨1,[],digits "2002020001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨1,[],digits "20021222120"⟩,
    ⟨1,[],digits "200202020"⟩,
    ⟨2,[(14,digits "22120121220122021202")],digits "20012202"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200212"⟩]

private theorem goodclear4 :
    valid (digits "20020200212") (pattern 4) clear routeclear4=true := by
  decide +kernel

theorem erase (a : Fin 5) :
    Trio.Panel (pattern a) (pattern 4) (tape clear) 192 11 := by
  match a with
  | 0 => exact verify goodclear0
  | 1 => exact verify goodclear1
  | 2 => exact verify goodclear2
  | 3 => exact verify goodclear3
  | 4 => exact verify goodclear4

def reset (s : Tape) := tape clear (reserve 11 s)

theorem restart (hn : 2≤n) (h : State x n i a) (l : drop x n=reset s) :
    State (steps x 132) (n+192) i 4 ∧ drop (steps x 132) (n+192)=s :=
  move (erase a) hn h l (Nat.add_comm i 11)

end Weight
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
