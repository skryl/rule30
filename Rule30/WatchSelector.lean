import Rule30.WatchTrim

/-!
After any number of binary additions the controller selects one of
the sixteen binary Boolean operations on the two result bits. All
selections take the same time and produce an ordinary accumulator.
-/
namespace Rule30.Watched.Control.Twelve.Quarter

open Store
open Gates (Op result)

def route (g : Op) : List Nat :=
  match g.val with
  | 0 => [0,0,2,6,1,0,3,3,3,3,3,3,3,3,3,3,3,3]
  | 1 => [0,4,1,3,1,0,0,1,0,0,1,0,5,5,3,3,3,3,3,3,3]
  | 2 => [0,4,1,5,1,0,0,5,2,3,4,3,1,0,3,3,3,3,3]
  | 3 => [0,4,17,3,0,1,0,1,3,1,4,0,0,0,3,0,5,3]
  | 4 => [6,1,0,1,3,14,1,0,2,1,11,3,3,3]
  | 5 => [0,4,1,1,1,0,1,3,2,1,0,1,3,3,3,3,3,3,3,3,3]
  | 6 => [0,4,14,1,0,1,1,0,1,1,0,2,3,2,8,5,3]
  | 7 => [0,4,3,0,3,1,0,0,1,0,0,1,0,0,1,0,0,5,0,4,3,3,3,3,3]
  | 8 => [0,4,3,0,3,1,0,4,8,1,0,0,1,0,3,3,3,3,3,3]
  | 9 => [0,9,3,0,1,4,1,2,11,1,2,0,0,3,3,3,3]
  | 10 => [0,7,3,1,3,3,3,3,3,3,3,3,3,3,3,3]
  | 11 => [0,8,1,6,0,0,5,1,4,2,1,2,1,0,1,3,3,3,3]
  | 12 => [0,4,3,2,0,3,1,0,4,3,1,4,1,2,1,0,1,3,3,3,3]
  | 13 => [0,4,3,6,11,3,2,1,4,3,3,3,3,3]
  | 14 => [0,9,3,0,10,1,2,5,6,3,5,3,3]
  | _ => [22,3,3,3,3,3,3,3,3,3,3]

def send (g : Op) := true::plan (route g)

def output (g : Op) (x : Nat) := Replay.out (route g) (tick true x)

theorem length (g : Op) : (plan (route g)).length=63 := by
  exact (show ∀ a : Op, (plan (route a)).length=63 by decide +kernel) g

theorem send_length (g : Op) : (send g).length=64 := by rw [send,List.length_cons,length]

def test (g : Op) (u v : Bool) :=
  Prefix.check (fun z => Replay.fits z (result g u v)) (send g) ⟨45,[pattern u v]⟩

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 12000 in
private theorem table : ∀ g : Op, ∀ u v : Bool, test g u v=true := by
  decide +kernel

variable {x : Nat} {u v : Bool}

theorem Word.decode (h : Word x u v) (g : Op) (cs : List Nat) :
    Held (output g x) (result g u v) ∧
      Gap (launchBits (send g++plan cs) x) 64 (input cs (output g x)) := by
  have k : Prefix.has ⟨45,[pattern u v]⟩ x := List.mem_singleton.mpr h
  obtain ⟨a,z,b,c⟩ := Prefix.sound (send g) k (table _ _ _)
  obtain ⟨e,f⟩ := Replay.sound b c
  refine ⟨f,?_⟩
  have j := execute a (plan cs)
  rw [send_length] at j
  change Gap _ _ (input cs (feed (send g) x >>> 1))
  rw [input,low e]
  exact j

theorem excess (x : Nat) (g : Op) (cs : List Nat) :
    First (launchBits (send g++plan cs) (block x)) 1 := by
  have f : Gap (launchBits (send g++plan cs) (block x)) 1
      (launchBits (plan (route g)++plan cs) (tick true (block x))) :=
    Gap.single _ _ _ (by simp)
  apply f.report
  rw [alarm_iff,launchBits,Control.center,Control.edge]
  have k : ∀ i : Op, (plan (route i)).head?=some false := by decide +kernel
  have v : (tick true (block x)).testBit 0=true :=
    ((Match.same (n:=12) (x:=block x) (y:=1992) (by unfold block;omega)).tick true 0 (by decide))
  obtain ⟨w,e⟩ := List.head?_eq_some_iff.mp (k g)
  rw [e]
  exact ⟨rfl,v⟩

end Rule30.Watched.Control.Twelve.Quarter
