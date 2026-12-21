import Rule30.BobbinLogicTailPrimeWeightTrigger

/-! A repeat unit of the 31-position experiment has a stable travelling marker.
On the late side of the reference collision it adds exactly 13 pulses,
independently of the earlier pulse count and of what follows the marker.
The earlier side of the collision, where the input count matters, remains open. -/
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

namespace Pilot

def cycle : List Tile := [0,0,2,2,0,3,3]

def w0 := digits "1222"
def w1 := digits "20012202020202020"
def w2 := digits "2001220122012212122"
def w3 := digits "2001220122012220212"

private def path0 : List Hop := [
    ⟨0,[],digits "20021220002020"⟩,
    ⟨1,[],digits "200202012221"⟩,
    ⟨2,[(14,digits "221201212201220212012220122")],digits "200122012201220021"⟩,
    ⟨2,[(14,digits "221201212201221200001212120121")],digits "20020200212200121220"⟩,
    ⟨1,[],digits "20212122202121221"⟩,
    ⟨3,[(14,digits "221201212201222212012220121"), (14,digits "1212120202001212120202001212002021201")],digits "2001212120121"⟩,
    ⟨3,[(14,digits "22120121220122121220202122"), (14,digits "121212020200121212020200121201220121202")],digits "20012202020202020"⟩]

private theorem lead0 : Trio.Panel w0 w1 (tape cycle) 206 12 := by
  have e : valid w1 w0 cycle path0=true := by decide +kernel
  exact verify e

private def path1 : List Hop := [
    ⟨1,[],digits "200202020212121"⟩,
    ⟨1,[],digits "20212201212121"⟩,
    ⟨2,[(14,digits "221201212201222120021202020202")],digits "200121202002121221"⟩,
    ⟨2,[(14,digits "22120121220122121212120021221")],digits "2002020021220012201220"⟩,
    ⟨1,[],digits "202121222021212221"⟩,
    ⟨3,[(14,digits "22120121220122221201222012201220"), (14,digits "121212020200121212020200121200202120021222")],digits "2001212120021212121"⟩,
    ⟨3,[(14,digits "2212012122012212122021212121212121"), (14,digits "1212120202001212120202001212012202002020122202")],digits "2001220122012212122"⟩]

private theorem lead1 : Trio.Panel w1 w2 (tape cycle) 206 13 := by
  have e : valid w2 w1 cycle path1=true := by decide +kernel
  exact verify e

private def path2 : List Hop := [
    ⟨1,[],digits "20012120202012222"⟩,
    ⟨1,[],digits "20202020202121"⟩,
    ⟨2,[(14,digits "22120121220122212122221")],digits "200121212002122"⟩,
    ⟨2,[(14,digits "22120121220122121220212122")],digits "20020200122020202"⟩,
    ⟨1,[],digits "202121212121212121"⟩,
    ⟨3,[(14,digits "2212012122012222202120122020202"), (14,digits "121212020200121212020200121220001220122002")],digits "2001212120020201"⟩,
    ⟨3,[(14,digits "2212012122012212122021212202"), (14,digits "12121202020012121202020012120122020020202")],digits "2001220122012220212"⟩]

private theorem lead2 : Trio.Panel w2 w3 (tape cycle) 206 13 := by
  have e : valid w3 w2 cycle path2=true := by decide +kernel
  exact verify e

private def path3 : List Hop := [
    ⟨1,[],digits "20012120202021201"⟩,
    ⟨1,[],digits "2020202020000"⟩,
    ⟨2,[(14,digits "221201212201222121222201")],digits "200121212002122"⟩,
    ⟨2,[(14,digits "22120121220122121220212122")],digits "20020200122020202"⟩,
    ⟨1,[],digits "202121212121212121"⟩,
    ⟨3,[(14,digits "2212012122012222202120122020202"), (14,digits "121212020200121212020200121220001220122002")],digits "2001212120020201"⟩,
    ⟨3,[(14,digits "2212012122012212122021212202"), (14,digits "12121202020012121202020012120122020020202")],digits "2001220122012220212"⟩]

private theorem lead3 : Trio.Panel w3 w3 (tape cycle) 206 13 := by
  have e : valid w3 w3 cycle path3=true := by decide +kernel
  exact verify e

def stock : Nat → Tape → Tape
  | 0, s => s
  | k+1, s => tape cycle (stock k s)

theorem pump (k : Nat) :
    Trio.Panel w3 w3 (stock k) (206*k) (13*k) := by
  induction k with
  | zero => exact Trio.Logic.idle _
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 206,Nat.add_comm _ 13]
    exact lead3.follow ih

theorem capture (k : Nat) :
    Trio.Panel w0 w3 (stock (k+3)) (206*(k+3)) (38+13*k) := by
  rw [show 206*(k+3)=206+(206+(206+206*k)) by omega,
      show 38+13*k=12+(13+(13+13*k)) by omega]
  exact lead0.follow (lead1.follow (lead2.follow (pump k)))

variable {x s : Tape} {n i : Nat}

/-- Repeating the same body preserves the count exactly, with an arbitrary
continuation restored at the same tick for every count. -/
theorem advance (k : Nat) (hn : 2≤n) (a : Distance x n i)
    (b : Mark (steps x (12*i)) n w3) (l : drop x n=stock k (reserve (13*k) s)) :
    Distance (steps x (156*k)) (n+206*k) i ∧
    Mark (steps (steps x (156*k)) (12*i)) (n+206*k) w3 ∧
    drop (steps x (156*k)) (n+206*k)=s := by
  rw [show 156*k=12*(13*k) by omega]
  exact Weight.Six.carry (pump k) hn a b l


/-- At the chosen cut the clock is eight ticks into its period.
Four ticks take it to the phase used by the passive repeat unit. -/
def phase := digits "1220"
def clock := digits "122020021220"
def seed : Nat := 0x694f84f

def origin (k : Nat) (s : Tape) := Rec.concat seed.testBit 28
  (Repeat.unscan phase.reverse (stock (k+3) (reserve 2 (reserve (38+13*k) s))))

private theorem release (hn : 2≤n) (h : Mark x n clock)
    (a : Window x n 28 seed.testBit) :
    Distance (steps x 4) (n+28) 2 ∧
    Mark (steps (steps x 4) 24) (n+28) w0 ∧ trace (steps x 4) (n+28) 4=phase.reverse := by
  have e : parts clock (phase.reverse.reverse++((stack 2).reverse++w0))
      [(12,digits "2020021201222020021220")] 28 seed=true := by decide +kernel
  obtain ⟨p,r⟩ := Live.split (parts_ok hn h a e).future
  obtain ⟨d,k⟩ := Live.split r
  exact ⟨d,⟨k⟩,p⟩

/-- The pivot seed under a single rotated pulse reaches the stable marker
after three bodies. Each subsequent body contributes 156 ticks and 206 rays.
No assumption on later incoming trits or on the continuation is needed. -/
theorem late (k : Nat) (hn : 2≤n) (h : Mark x n clock) (d : drop x n=origin k s) :
    Mark (steps x (484+156*k)) (n+28+206*(k+3)) w3 ∧
    drop (steps x (484+156*k)) (n+28+206*(k+3))=s := by
  rw [origin] at d
  obtain ⟨a,t⟩ := Stage.unpack d
  obtain ⟨clk,tag,pre⟩ := release hn h a
  have w : drop (steps x 4) (n+28) = stock (k+3) (reserve 2 (reserve (38+13*k) s)) := by
    rw [Repeat.before,pre,t,Repeat.packed]
  have r := capture k
  have l : drop (steps (steps x 4) 24) (n+28)=
      stock (k+3) (reserve (38+13*k) s) := by
    rw [show 24=12*2 by rfl,Repeat.before,show trace _ _ _=stack 2 from clk,
        w,r.shift,reserve,Repeat.packed]
  obtain ⟨q,m⟩ := r.issue (by omega) tag l
  rw [show 484+156*k=4+24+12*(38+13*k) by omega,steps_add,steps_add]
  exact ⟨m,by rw [Repeat.before,show trace _ _ _=stack (38+13*k) from q,r.after l,reserve,Repeat.packed]⟩

end Pilot
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
