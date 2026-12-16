import Rule30.CouplerArchiveBand

/-! Ordinary KEEP passes produce the same eight-way code at
offset four, irrespective of the eastern continuation. -/
namespace Rule30.Coupler.Archive.Pickup
open Center.Reverse (word short)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option Elab.async false

variable {x : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c : Bool}

def sample (n w t j : Nat) : Option Bool :=
  let y := move t n w
  if t≤j ∧ j-t<y.1 then some (y.2.testBit (j-t)) else none

theorem point {z : Bool} (h : word x i n=w) (e : sample n w t k=some z) :
    run x t (i+k)=z := by
  have d := beginSeg x i n
  rw [h] at d
  have g := moved d t
  rw [sample] at e
  split at e
  · rename_i p
    rw [show i+↑k=i+↑t+↑(k-t) by omega,g _ p.2]
    exact Option.some.inj e
  contradiction

def chunk (a b c : Bool) (u n j v : Nat) :=
  (List.range n).all (fun t=>sample 102 (mark+2^52*Triple.code a b c) t (j+52)
    == some (v.testBit (u+t)))

def checked (a b c : Bool) :=
  let v := pulse a b c
  chunk a b c 0 26 4 v && chunk (!a) b (c ^^ b) 26 26 17 v &&
  chunk a b c 52 26 30 v && chunk (!a) b (c ^^ b) 78 9 43 v

set_option maxHeartbeats 13000000 in
theorem segments (a b c : Bool) : checked a b c=true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

def Slice (x : Row) (u n j v : Nat) := ∀t<n,run x t j=v.testBit (u+t)

theorem piece (h : Belt x a b c) (e : chunk a b c u n k v=true) :
    Slice x u n k v := by
  have d : word x (-52) 102=mark+2^52*Triple.code a b c := by
    rw [show 102=52+50 by decide,joined,signature h.1,
      show (-52:Int)+↑(52:Nat)=0 by decide]
    rw [show word x 0 50=Triple.code a b c from h.2]
  intro t y
  have g := point d (eq_of_beq (List.all_eq_true.mp e t (List.mem_range.mpr y)))
  rwa [show (-52:Int)+↑(k+52:Nat)=k by omega] at g

theorem tone (h : Belt x a b c) : Trace x 4 (pulse a b c) := by
  have s := segments a b c
  simp only [checked,Bool.and_eq_true] at s
  have z := turn h
  have q := turn z
  rw [Bool.not_not,show (c ^^ b ^^ b)=c by cases b <;> cases c <;> decide] at q
  have q₁ := turn q
  have d := piece h s.1.1.1
  have e := piece z s.1.1.2
  have f := piece q s.1.2
  have g := piece q₁ s.2
  rw [Echo.compose] at f
  rw [Echo.compose,Echo.compose] at g
  intro t l
  by_cases j : t<26
  · simpa using d t j
  by_cases k : t<52
  · have y := e (t-26) (by omega)
    rw [station,view_run,view,←run_add,show 26*1+(t-26)=t by omega] at y
    exact y
  by_cases r : t<78
  · have y := f (t-52) (by omega)
    rw [station,view_run,view,←run_add,show 26*(1+1)+(t-52)=t by omega] at y
    exact y
  have y := g (t-78) (by omega)
  rw [station,view_run,view,←run_add,show 26*(1+1+1)+(t-78)=t by omega] at y
  exact y

end Rule30.Coupler.Archive.Pickup
