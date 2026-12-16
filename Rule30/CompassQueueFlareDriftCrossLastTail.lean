import Rule30.CompassQueueFlareDriftCrossLastEdit

/-! After reading site 10 once, the last two clock samples alone display every subsequent state. They also determine the next wait. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Scan.Switch (arrive testAt)
open Bell.Crest.Scan.Relay (Contact)
open Center.Reverse (word)

def reading (f : Nat → Bool) (t : Nat) :=
  if f t then Scan.low pair01 else if f (t-1) then single true else Scan.low []

def waitMore (f : Nat → Bool) (t : Nat) := if f t then 5 else 6
def checkAt (k : Nat) : Nat → Nat
  | 0 => testAt k
  | j+1 => stamp k + 11*(j/2) + 5*(j%2)
def see (k : Nat) (a b c : Bool) : Nat → Cfg
  | 0 => single (path k a b c (testAt k) 10)
  | j+1 => reading (sensor k a b c) (checkAt k (j+1))

theorem advance (k : Nat) : checkAt k 1=checkAt k 0+15 := by
  simp [checkAt,stamp,testAt];omega

theorem cycle (j : Nat) : stepN (single true) (j+1)=Scan.steady 0 j := by
  rw [Nat.add_comm,splitAt]
  exact Scan.living 0 j

theorem silent {f : Nat → Bool} (h : Quiet f) (k j : Nat) :
    let t := checkAt k (j+1)
    reading f t=Scan.steady 0 j ∧ checkAt k (j+2)=t+waitMore f t := by
  dsimp only
  rw [reading,waitMore,h _,h _,clock,clock]
  by_cases e : j%2=0
  · rw [same (i:=40+39*↑(checkAt k (j+1))) (j:=40+39*50)
      (by simp only [checkAt,stamp];omega),show bit (40+39*50)=true by decide,
      if_pos rfl,if_pos rfl,Scan.steady,if_pos e]
    exact ⟨rfl,by simp only [checkAt];omega⟩
  rw [same (i:=40+39*↑(checkAt k (j+1))) (j:=40+39*55)
      (by simp only [checkAt,stamp];omega),
    same (i:=40+39*↑(checkAt k (j+1)-1:Nat)) (j:=40+39*54)
      (by simp only [checkAt,stamp];omega),show bit (40+39*55)=false by decide,
    show bit (40+39*54)=true by decide,Scan.steady,if_neg e]
  simp only [Bool.false_eq_true,if_false,if_true]
  exact ⟨rfl,by simp only [checkAt];omega⟩

theorem stops {f : Nat → Bool} (h : Hit f (stamp k)) :
    reading f (checkAt k 1)=Scan.low [] := by
  have u := h.1 (stamp k-1) (by unfold stamp;omega)
  rw [show checkAt k 1=stamp k by simp [checkAt],reading,h.2.1,u,h.2.2.2.2]
  rfl

theorem forever (l : 0<k) (v : value a b c=true) :
    Quiet (sensor k a b c) ∧ ∀j,
      see k a b c j=stepN (single true) j ∧ ¬CTS.halted (see k a b c j) ∧
      checkAt k (j+1)=checkAt k j+(if j=0 then 15 else waitMore (sensor k a b c) (checkAt k j)) := by
  have h := (devices l a b c).2 v
  refine ⟨h,fun j => ?_⟩
  cases j with
  | zero =>
    rw [see,pin l,v]
    refine ⟨rfl,⟨?_,advance k⟩⟩
    intro u;cases u
  | succ j =>
    have g := silent h k j
    rw [see,g.1,cycle,if_neg (by omega)]
    exact ⟨rfl,(Scan.steady_step ..).1,g.2⟩

theorem emptyAt (l : 0<k) (v : value a b c=false) :
    see k a b c 0=single false ∧ see k a b c 1=stepN (single false) 1 ∧
    First (fun j => CTS.halted (see k a b c j)) 1 ∧
    First (double (sensor k a b c)) (checkAt k 1) := by
  have h := (devices l a b c).1 v
  have e : see k a b c 0=single false := by rw [see,pin l,v]
  have d : see k a b c 1=Scan.low [] := stops h
  refine ⟨e,d.trans (Scan.high_zero []).symm,⟨?_,?_⟩,?_⟩
  · dsimp only;rw [d];rfl
  · intro j r;dsimp only;rw [show j=0 by omega,e];intro z;cases z
  rw [show checkAt k 1=stamp k by simp [checkAt]];exact h.first

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
