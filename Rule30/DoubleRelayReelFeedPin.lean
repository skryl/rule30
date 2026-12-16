import Rule30.DoubleRelayReelFeed

/-!
At a visit the 38 immediate western sites differ between commands
at one literal site. A single edit there changes just C among all
eight successor sites. This local edit can disturb more distant
program sites. The admitted C can instead be edited after arrival,
leaving the entire future western supply intact.
-/
namespace Rule30.DoubleRelay.Reel.Feed
open Packet Routing Routing.Op
open Nand (Pair gate frame)
set_option Elab.async false

def word (h : Bool) := if h then 6408515041 else 6408515057
def witness (h : Bool) : Row := fun i => (word h+3*2^38).testBit (i+41).toNat
def port (x : Row) := Recurrent.toggle x (-34)

variable {x y : Row} {p : Pair} {c h : Bool}

private theorem prior (h : Bool) : gate.Present (witness h) := by
  have e (h : Bool) (i : Fin 15) : (12383:Nat).testBit i.val=witness h (-15+i.val) :=
    by decide +revert +kernel
  exact fun i hi => e h ⟨i,hi⟩

private theorem resulting (h : Bool) : (restore h).Present (gate.turn (witness h)) := by
  have z : Has (witness h) (-41) 48 (word h+3*2^38) := by
    intro i _
    rw [witness,show (-41:Int)+i+41=i by omega]
    simp
  have a (h : Bool) : agree 26 (evolve (word h+3*2^38) 11) (key h)=true :=
    by decide +revert +kernel
  have out := (z.after (m:=26) 11 (by decide)).replace (Nat.le_refl _) (a h)
  intro i hi
  change (key h).testBit i=run (witness h) 11 (-26+i+11-15)
  rw [out i hi]
  congr 1
  omega

theorem block (l : LeftEq x (pre h y)) (d : packet x p c) : Has x (-38) 38 (word h) := by
  have e := prepare (y:=(restore h).load y) l d
  obtain ⟨u,s⟩ := readied Nand.safe e
  have b := readied (safe h) s
  have z := resulting h
  have a : Pins (gate.turn (aligned x)) 26 (gate.turn (witness h)) := by
    intro i lo hi
    let k := (i+26).toNat
    have small : k<26 := by dsimp [k];omega
    have q := (b.1 k small).symm.trans (z k small)
    have v : -(↑(restore h).width:Int)+k=i := by
      change -26+(k:Int)=i
      dsimp [k];omega
    rwa [v] at q
  have r := recover Nand.safe u (prior h) a
  intro i hi
  have v := r (-41+i) (by change -(↑(15+26):Int)≤_;omega) (by omega)
  have f (h : Bool) (i : Fin 38) :
      (word h).testBit i.val=witness h (-41+i.val) := by decide +revert +kernel
  rw [f h ⟨i,hi⟩,← v,aligned]
  congr 1
  omega

theorem literal (l : LeftEq x (pre h y)) (d : packet x p c) :
    x (-34)=(!h) := by
  have e (h : Bool) : (word h).testBit 4=(!h) := by decide +revert +kernel
  exact ((block l d) 4 (by decide)).symm.trans (e h)

theorem wordDiff (h : Bool) : word h ^^^ (1 <<< 4)=word (!h) :=
  by decide +revert +kernel

theorem only (x : Row) (i : Int) : port x i ≠ x i ↔ i= -34 :=
  Recurrent.toggle_one _ _ _

theorem isolated (l : LeftEq x (pre h y)) (d : packet x p c) :
    packet (frame (port x) 1) (update p c) (!h) := by
  let z : Row := fun i => if i<0 then pre (!h) y i else x i
  have a : LeftEq z (pre (!h) y) := fun i hi => if_pos hi
  have b : packet z p c := by
    intro i hi
    dsimp only [z]
    rw [if_neg (by omega)]
    exact d i hi
  have f : Has (port x) (-38) 38 (word (!h)) := by
    rw [← wordDiff]
    exact Recurrent.changed (block l d) 4
  have whole : ∀ i, -38≤i → port x i=z i := by
    intro i lo
    by_cases hi : i<0
    · let k := (i+38).toNat
      have small : k<38 := by dsimp [k];omega
      have e := (f k small).symm.trans (block a b k small)
      rwa [show -38+(k:Int)=i by dsimp [k];omega] at e
    · simp [z,port,Recurrent.toggle,hi,show i≠ -34 by omega]
  intro i hi
  rw [(returned a b).2 i hi]
  change run z 26 (0+i-12)=run (port x) 26 (0+i-12)
  exact light_cone (fun j lo _ => (whole j (by omega)).symm)

end Rule30.DoubleRelay.Reel.Feed
