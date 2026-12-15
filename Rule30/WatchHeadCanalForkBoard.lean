import Rule30.WatchHeadCanalLaneEarly
import Rule30.WatchHeadCanalDockSeedClock

/-! A single common western preparation for all four two-letter
inputs. Exactly two sites are variable. Both use literal polarity. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def station (n : Nat) := site (8192+n)
def base (n : Nat) := site (1089+n)
def root (n : Nat) := station n+16-7090
def seed : Nat := 0x4449d07
def cap : Nat := 4564
def sky (n : Nat) : Row := fun i => seed.testBit (i-root n).toNat
def setup (n : Nat) := Latch.fit (sky n) 7090 (station n+15)
  (lay (station n) 0 cap)

def change (z : Nat) (a b : Bool) (k : Nat) :=
  (z ^^^ (if a then 0 else 2^(k+22))) ^^^ (if b then 2^(k+17) else 0)
def board (n : Nat) (a b : Bool) :=
  trial (trial (setup n) (root n+22) a) (root n+17) b
def raw (a b : Bool) := change seed a b 0

variable (n : Nat) (a b : Bool)

theorem location : root n=base n+284149 := by
  unfold root station base site
  omega

theorem surface : Top (setup n) (root n) seed := by
  intro i
  have h := (Latch.fitted (sky n) 7090 (station n+15) (lay (station n) 0 cap)).2
    0 (by decide) (root n+↑i) (by unfold root;omega)
  rw [run,run] at h
  rw [setup,h,sky,show (root n+↑i-root n).toNat=i by omega]

theorem landing (i : Int) (l : i≤station n+15) :
    run (setup n) 7090 i=lay (station n) 0 cap i := by
  rw [setup,(Latch.fitted _ _ _ _).1]
  exact if_pos l

theorem active : Lower (run (setup n) 7090) (station n) 0 := by
  intro i
  rw [landing _ _ (by omega),lower]

theorem rear : Lower (run (setup n) 7090) (Latch.origin 7090 (1089+n)) 8 := by
  have l := (active n).west.west.west.west.west.west.west.west
  rw [show station n-41-41-41-41-41-41-41-41=Latch.origin 7090 (1089+n) by
    unfold station Latch.origin Latch.distance site;omega] at l
  exact l

theorem fixed (i : Int) (f : i≠root n+22) (g : i≠root n+17) :
    board n a b i=setup n i := by rw [board,trial,if_neg g,trial,if_neg f]

theorem inputs : board n a b (root n+22)=a ∧ board n a b (root n+17)=b := by
  rw [board,trial,trial,if_neg (by omega),if_pos rfl,trial,if_pos rfl]
  exact ⟨rfl,rfl⟩

theorem low : Lower (board n a b) (base n) 0 := by
  intro i
  have h := location n
  rw [fixed _ _ _ _ (by omega) (by omega)]
  exact Latch.initial (rear n) i

theorem replacement {x : Row} {j : Int} {z k : Nat}
    (h : Top x j z) (e : j+↑k=root n)
    (p : x (root n+22)=true) (q : x (root n+17)=false) :
    Top (trial (trial x (root n+22) a) (root n+17) b) j (change z a b k) := by
  intro i
  by_cases l : i=k+22
  · rw [l,trial,if_neg (by omega),trial,if_pos (by omega),change,Nat.testBit_xor,
      Nat.testBit_xor,←h,show j+↑(k+22:Nat)=root n+22 by omega,p]
    cases a <;> cases b <;> simp [Nat.testBit_two_pow]
  by_cases w : i=k+17
  · rw [w,trial,if_pos (by omega),change,Nat.testBit_xor,Nat.testBit_xor,←h,
      show j+↑(k+17:Nat)=root n+17 by omega,q]
    cases a <;> cases b <;> simp [Nat.testBit_two_pow]
  rw [trial,if_neg (by omega),trial,if_neg (by omega),change,Nat.testBit_xor,Nat.testBit_xor,h]
  cases a <;> cases b <;> simp [Nat.testBit_two_pow,Ne.symm l,Ne.symm w]

theorem prepared : setup n (root n+22)=true ∧ setup n (root n+17)=false := by
  rw [show (22:Int)=↑(22:Nat) from rfl,show (17:Int)=↑(17:Nat) from rfl,surface,surface]
  decide +kernel

theorem exposed : Top (board n a b) (root n) (raw a b) :=
  replacement n a b (surface n) (by simp) (prepared n).1 (prepared n).2

theorem advance {x : Row} {j : Int} {z : Nat} (h : Top x j z) (t : Nat) :
    Top (run x t) (j+↑t) (Ray.walk z t) := by
  intro i
  rw [←h.run t,frame,show j+↑t+↑i=j+↑i+↑t by omega]

theorem switch {x : Row} {j : Int} {z : Nat} (h : Top x j z) (k : Nat) :
    Top (flip x (j+↑k)) j (z ^^^ 2^k) := by
  intro i
  rw [flip,trial,Nat.testBit_xor,Nat.testBit_two_pow,h,h]
  by_cases p : i=k
  · simp [p]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

def code (n : Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := base n+1
  data w := List.ofFn fun i : Fin 284175 =>
    board n (w.head?.getD false) (w.tail.head?.getD false) (base n+1+↑i.val)

theorem installed : (code n).row [a,b]=board n a b := by
  have h := location n
  funext i
  rw [Encoding.row]
  dsimp only [code,List.head?_cons,List.tail_cons,Option.getD_some]
  by_cases e : i≤base n
  · rw [if_pos (by omega),wall_read]
    have p := low n a b (base n+1-i-1).toNat
    rw [show base n-↑(base n+1-i-1).toNat=i by omega] at p
    exact p.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show base n+1+↑(i-(base n+1)).toNat=i by omega]
  rename_i f
  simp only [List.length_ofFn] at f
  have l : raw a b<2^27 := by cases a <;> cases b <;> decide +kernel
  have p := exposed n a b (i-root n).toNat
  rw [show root n+↑(i-root n).toNat=i by omega,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by omega)))] at p
  rw [p]
  simp only [List.length_ofFn]
  simp [Period.read]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
