import Rule30.WatchHeadCanalForkResult

/-! A fixed western preparation coupled to seven raw Queue
installations. All dates in this construction are internal proof
coordinates. The only observable is the stationary pair 01. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Fast (Top Clock)
open Compass.Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)

def T : Nat := 33148
def wallAt (n : Nat) := site (33172+n)
def root (n : Nat) := wallAt n-2994
def start (n : Nat) := root n-66296
def endAt (n : Nat) := wallAt n-36142
def cap : Nat := 74
def payload : Nat := 0x1e5f68ec78
def pin (a : Bool) := if a then 24 else 21
def head (a : Bool) := payload ^^^ (if a then 2^32 else 0)
def bits : Word → Nat
  | [] => payload ^^^ 2^9 ^^^ 2^10
  | [a] => head a ^^^ 76
  | a::b::_ => head a ^^^ (if b then 0 else 2^(pin a))

def spill (n : Nat) (x : Row) (z : Nat) : Row :=
  fun i => if root n≤i then z.testBit (i-root n).toNat else x i

theorem location (n : Nat) : root n=site n+1357058 ∧ start n+↑T=endAt n := by
  unfold start root endAt T wallAt site
  omega

theorem size (w : Word) : bits w<2^37 := by
  match w with
  | [] => decide +kernel
  | [a] => cases a <;> decide +kernel
  | a::b::_ => rw [bits];cases a <;> cases b <;> decide +kernel

def sky (n z : Nat) : Row := fun i => z.testBit (i-start n).toNat

def setup (n z : Nat) :=
  Latch.fit (sky n z) T (wallAt n+7) (lay (wallAt n) 2 cap)

def board (n z : Nat) (w : Word) := spill n (setup n z) (bits w)

variable (n z : Nat)

theorem exposed (w : Word) : Top (board n z w) (root n) (bits w) := by
  intro i
  rw [board,spill,if_pos (by omega),show (root n+↑i-root n).toNat=i by omega]

theorem western (w : Word) (i : Int) (h : i<root n) :
    board n z w i=setup n z i := by rw [board,spill,if_neg (by omega)]

theorem high (i : Nat) :
    setup n z (start n+↑(36150:Nat)+↑i)=z.testBit (36150+i) := by
  have h := (Latch.fitted (sky n z) T (wallAt n+7) (lay (wallAt n) 2 cap)).2
    0 (by omega) (start n+↑(36150:Nat)+↑i) (by unfold start root T;omega)
  rw [run,run] at h
  rw [setup,h,sky,show (start n+↑(36150:Nat)+↑i-start n).toNat=36150+i by omega]

theorem landing (i : Int) (l : i≤wallAt n+7) :
    run (setup n z) T i=lay (wallAt n) 2 cap i := by
  rw [setup,(Latch.fitted _ _ _ _).1]
  exact if_pos l

theorem active : Lower (run (setup n z) T) (wallAt n) 2 := by
  intro i
  rw [landing _ _ _ (by omega),lower]

theorem rear : Lower (run (setup n z) T) (Latch.origin T n) 8 := by
  have h := Fork.westward (active n z) 19
  rw [show wallAt n-41*↑(19:Nat)=Latch.origin T n by
    unfold wallAt T Latch.origin Latch.distance site;omega] at h
  exact h.phase (by decide)

theorem bottom (w : Word) : Lower (board n z w) (site n) 0 := by
  intro i
  rw [western _ _ _ _ (by rw [(location n).1];omega)]
  exact Latch.initial (rear n z) i

def code (n z : Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := site n+1
  data w := List.ofFn fun i : Fin 1357094 => board n z w (site n+1+↑i.val)

theorem installed (w : Word) : (code n z).row w=board n z w := by
  have h := (location n).1
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases e : i≤site n
  · rw [if_pos (by omega),wall_read]
    have p := bottom n z w (site n+1-i-1).toNat
    rw [show site n-↑(site n+1-i-1).toNat=i by omega] at p
    exact p.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show site n+1+↑(i-(site n+1)).toNat=i by omega]
  rename_i f
  simp only [List.length_ofFn] at f ⊢
  have p := exposed n z w (i-root n).toNat
  rw [show root n+↑(i-root n).toNat=i by omega,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (size w) (Nat.pow_le_pow_right (by decide) (by omega)))] at p
  rw [p]
  simp [Period.read]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
