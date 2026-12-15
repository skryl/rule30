import Rule30.WatchHeadCanalLatchTrial

/-! The physical state immediately west of the second site.
Only five eight-cell words are reached, including both first-edit
histories. Three literal cells encode the decision. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Center.Reverse (word)
open Watched.Control.Motion.Vault.Ray (walk)
open Dual.Guard (move splitWord same)
set_option maxRecDepth 4500

def lateSite (t : Nat) := point t+4
def register (y : Row) (r : Int) := word y (r-8) 8
def enable (y : Row) (r : Int) := y (r-6) && !y (r-2)
def claimed (y : Row) (r : Int) := enable y r && y (r-1)
def waiting (y : Row) (r : Int) := enable y r && !y (r-1)
def output (y : Row) (r : Int) := enable y r && (y (r-1) || y r)
def bytes (a b e : Bool) := if e then (if b then 0x4a else 0xc6) else
  if b then (if a then 0x86 else 0x06) else 0x8a
def Below (t : Nat) (y : Row) := ∀i<lateSite t-8,y i=run (pad t) 4 i

theorem partition (y : Row) (r : Int) :
    word y (r-16) 17=word y (r-16) 8+256*register y r+65536*(y r).toNat := by
  rw [splitWord _ _ 8 9,show r-16+↑(8:Nat)=r-8 by omega,splitWord _ _ 8 1,
    show r-8+↑(8:Nat)=r by omega,register]
  have q : word y r 1=(y r).toNat := by simp [word]
  rw [q];omega

theorem lowerHalf (t : Nat) :
    word (run (pad t) 4) (lateSite t-16) 8=0x28 := by
  have q := move (pad t) (point t-16) 4 (n:=8) (w:=25) (by decide)
  rw [show point t-16+↑(4:Nat)=lateSite t-16 by unfold lateSite;omega,full] at q
  rw [q];decide +kernel

variable {t : Nat} {x y : Row} {a b : Bool}

theorem Below.value (h : Below t y) :
    word y (lateSite t-16) 17=0x28+256*register y (lateSite t)+65536*(y (lateSite t)).toNat := by
  rw [partition,same (y:=run (pad t) 4) (fun i _ l => h i (by omega)),lowerHalf]

theorem below (w : ∀i<point t,x i=pad t i) (e f : Bool) :
    Below t (middle x (point t) e f) := by
  have l : ∀i<point t,edit x (point t) e i=pad t i :=
    fun i g => (west _ _ e i g).trans (w i g)
  intro i g
  unfold lateSite at g
  rw [middle,west _ _ _ _ (by omega)]
  exact (Sluice.ordinary _ (point t) 4).west (x:=pad t) l 4 (by decide) i (by omega)

theorem seen (w : ∀i<point t,x i=pad t i) (p : word x (point t) 9=profile a b)
    (e f : Bool) :
    register (middle x (point t) e f) (lateSite t)=bytes a b e := by
  have z : word x (point t-16) 25=inlet a b := by
    have r : word x (point t-16) 16=0x6a08 := by
      rw [same (y:=pad t) (fun i _ l => w i (by omega)),packet]
    rw [splitWord _ _ 16 9,r,show point t-16+↑(16:Nat)=point t by omega,p];rfl
  have k := changedWord x (point t-16) e (w:=25) (by decide)
  rw [show point t-16+16=point t by omega,z] at k
  have u := move (edit x (point t) e) (point t-16) 4 (n:=17) (w:=25) (by decide)
  rw [k,show point t-16+↑(4:Nat)=lateSite t-16 by unfold lateSite;omega] at u
  have r := (below w e f).value
  have h := changedWord (run (edit x (point t) e) 4) (lateSite t-16) f (w:=17) (by decide)
  rw [u,show lateSite t-16+16=point t+4 by unfold lateSite;omega] at h
  change word (middle x (point t) e f) (lateSite t-16) 17=_ at h
  rw [h] at r
  have g := congrArg (fun w : Nat => (w/256)%256) r
  have test : (patch (walk (patch (inlet a b) e) 4%2^17) f/256)%256=bytes a b e := by
    cases a <;> cases b <;> cases e <;> cases f <;> decide +kernel
  have s : register (middle x (point t) e f) (lateSite t)<256 := Center.Reverse.short ..
  dsimp only at g
  rw [test] at g
  omega

def permitBit (z : Nat) := z.testBit 2 && !z.testBit 6
def outputBit (z : Nat) (v : Bool) := permitBit z && (z.testBit 7 || v)

theorem leads (y : Row) (r : Int) :
    enable y r=permitBit (register y r) ∧ y (r-1)=(register y r).testBit 7 := by
  unfold register permitBit enable
  rw [Center.word_bit _ _ (show 2<8 by decide),Center.word_bit _ _ (show 6<8 by decide),
    Center.word_bit _ _ (show 7<8 by decide),
    show r-8+↑(2:Nat)=r-6 by omega,show r-8+↑(6:Nat)=r-2 by omega,
    show r-8+↑(7:Nat)=r-1 by omega]
  exact ⟨rfl,rfl⟩

theorem states {r : Int} {e : Bool} (h : register y r=bytes a b e) :
    claimed y r=(a && b && !e) ∧ waiting y r=(!a && b && !e) ∧
    output y r=(b && !e && (a || y r)) := by
  rw [claimed,waiting,output,(leads y r).1,(leads y r).2,h]
  cases a <;> cases b <;> cases e <;> cases y r <;> decide +kernel

end Rule30.Cable.Latch
