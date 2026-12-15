import Rule30.WatchHeadBeaconClock

/-!
The returned right portion and the advancing left edge expose
two copies of every active bit. The near copy is at a known ray
once the unary length is read. The far copy is expressed again
on fresh rays at each launch.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame add)
open HeadRom (Deck)

def train (z : Word) : HeadContact.Train where
  seed := model z
  site := -↑(gap z.length)
  period := period z
  active := by rw [period,power];exact Nat.two_pow_pos _
  start := by
    have g := edge z (HeadEmitter.model false) 0
    rw [Ruler.origin,tip] at g
    simpa using g
  ready := fun j a => returned z j (by unfold width;omega)

theorem room (z : Word) : 5≤(train z).distance 0 := by
  have g := (train z).value 0 1
  have h := ((train z).bounds 0).1
  rw [show 2^0*1=1 by decide,HeadContact.Train.phase,Nat.mul_one,
    HeadContact.Train.ray] at g
  change frame (model z) (period z) (-↑(gap z.length)-↑((train z).distance 0))=true at g
  by_cases a : 5≤(train z).distance 0
  · exact a
  rw [returned _ _ (by unfold width;omega)] at g
  have v : model z (-↑(gap z.length)-↑((train z).distance 0))=false :=
    (train z).start.2 _ (by change _< -(↑(gap z.length):Int);omega)
  exact False.elim (Bool.false_ne_true (v.symm.trans g))

def q (z : Word) : Queue.Panel where
  e := train z
  i := 0
  room := room z

def live (z : Word) (d : Deck) (s : Nat) := frame (seed z d) (period z*s+1)

theorem rate (z : Word) : (q z).P=period z := by
  change period z*2^0=period z
  rw [Nat.pow_zero,Nat.mul_one]

theorem time (z : Word) (d : Deck) (s t : Nat) :
    frame (live z d s) (period z*t)=live z d (s+t) := by
  rw [live,←add,live,Nat.mul_add,show period z*s+1+period z*t=period z*s+period z*t+1 by omega]

theorem tick (z : Word) (d : Deck) (s t : Nat) :
    (q z).after (live z d s) t=live z d (s+t) := by
  rw [Queue.Panel.after,rate,time]

theorem reference (z : Word) (d : Deck) (s : Nat) (j : Int) (a : j≤(q z).source) :
    live z d s j=(q z).stream s j := by
  rw [(q z).fromSeed,rate,live,lower _ _ _ _ (by change j≤ -↑(gap z.length)-2 at a;omega)]
  rfl

theorem program (z : Word) (d : Deck) (s : Nat) (j : Int) (h : 0≤j) :
    live z d s j=HeadRom.live d s j := by
  have e : (period z*s+1)%30=(32*s+1)%30 := by
    rw [Nat.add_mod,Nat.add_mod (32*s),Nat.mul_mod,Nat.mul_mod 32,period,samePhase]
  rw [live,upper _ _ _ _ h,HeadRom.live,HeadRom.reduce (by decide) (HeadRom.reset d) _ _ h,
    HeadRom.reduce (by decide) (HeadRom.reset d) (32*s+1) _ h,e]

theorem restored (z : Word) (s : Nat) (j : Int) (a : -↑(width z)≤j) :
    frame (model z) (period z*s) j=model z j := by
  induction s generalizing j with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ s ih => rw [Nat.mul_succ,add,Ruler.same ih _ _ a,returned _ _ a]

theorem near (z : Word) (d : Deck) (s t : Nat) (j : Int)
    (lo : -↑(width z)≤j) (hi : j≤0) :
    frame (live z d s) t j=frame (model z) (t+1) j := by
  rw [live,←add,lower _ _ _ _ hi,show period z*s+1+t=period z*s+(t+1) by omega,
    add,Ruler.same (restored z s) _ _ lo]

theorem firstTap : Counter.tap 0=3 := by decide +kernel

theorem tapBound (i : Nat) : 3≤Counter.tap i := by
  cases i with
  | zero => rw [firstTap];decide
  | succ i => rw [←firstTap];exact Nat.le_of_lt (Counter.increasing (by omega))

theorem duplicate (z : Word) (d : Deck) (s t i : Nat) (a : i<z.length) (h : t≤2) :
    frame (live z d s) t (cell z (t+1) i)=
      (Fanout.observe z t)[i]'(by simpa using a) := by
  have e := below z (t+1) i a
  have f := tapBound i
  rw [near _ _ _ _ _ (by unfold width cell tip;omega) (by omega)]
  exact input z (HeadEmitter.model false) t i a

theorem far (z : Word) (d : Deck) (s t i : Nat) (a : i<z.length) :
    frame (live z d s) t (cell z (period z*s+t+1) i)=
      (Fanout.observe z t)[i]'(by simpa using a) := by
  have l : 2^z.length ∣ period z*s := Nat.dvd_mul_right_of_dvd (fullPeriod z) _
  have e : Fanout.observe z (period z*s+t)=Fanout.observe z t := by
    rw [←Fanout.compose,Fanout.return_word _ _ l]
  rw [live,←add,show period z*s+1+t=period z*s+t+1 by omega]
  have g := input z (HeadEmitter.seed false d) (period z*s+t) i a
  simp only [e] at g
  exact g

end Rule30.HeadBeacon
