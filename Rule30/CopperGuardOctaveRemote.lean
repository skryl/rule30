import Rule30.CopperGuardOctaveAlarm

/-! Genuine Seven transmitter. A scheduled receiver is printed
once on the initial western side. Only the diagnostic theorem
below changes a live cell. There is no change to the reported orbit.
-/
namespace Rule30.Copper.GuardOctave
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick (wall clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option Elab.async false
open Quick (Agree Ready)
open Quick.Seven
open Quick.Seven.Jump (front time)
open Quick.Decade (packed rewind)
namespace Flight


def left (n : Nat) (s : Bool) := rewind (socket s) Jump.schedule 0 (time n)
def initial (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  packed (left n (Jump.positive g)) (Jump.word n (Jump.select g) a b u)
def landed (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  Quick.Decade.word (Jump.word n (Jump.select g) a b u) Jump.schedule (time n)
def date (n : Nat) := time n+10
def strike (x : Row) : Row := fun i => if i=6 then !x i else x i

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

theorem accepted :
    Quick.Decade.Accepts (Jump.word n (Jump.select g) a b u) Jump.schedule (time n) :=
  (Jump.prepared _ _ _ _).accepts (Jump.source_word _ _ _ _ _)

theorem land : run (initial n g a b u) (time n)=
    packed (socket (Jump.positive g)) (landed n g a b u) :=
  (accepted n g a b u).final _

theorem value :
    Agree (landed n g a b u) (front (Jump.pulse (Jump.select g) a b)) 25 :=
  (Jump.prepared _ _ _ _).payload_word (Jump.source_word _ _ _ _ _)

theorem carrier :
    run (initial n g a b u) (time n) 6=Jump.pulse (Jump.select g) a b := by
  rw [land,show (6:Int)=1+↑(5:Nat) by decide,Quick.Decade.east,
    value _ _ _ _ _ 5 (by decide)]
  exact (show ∀p : Bool,(front p).testBit 5=p by decide) _

theorem invisible : Clean (initial n g a b u) (time n) := by
  have k (i : Nat) (l : i<time n) :
      run (initial n g a b u) i 0=decide (i%7≠6) :=
    ((accepted n g a b u).pin _ _ l).trans (Quick.Seven.zero i)
  rintro i l ⟨w,y,z⟩
  by_cases j : i<time n
  · rw [k _ (by omega),decide_eq_false_iff_not] at y
    rw [k _ j,decide_eq_false_iff_not] at z
    omega
  rw [show i=time n by omega,land] at z
  have e := (pins (value n g a b u) (Jump.positive g) false).1 0 (by decide)
  rw [toggle,if_neg (by decide),Nat.xor_zero,(schedule _).1] at e
  exact Bool.noConfusion (z.symm.trans e)

theorem generated :
    Answer (initial n g a b u) (date n) (Quick.Program.value g a b) := by
  apply Answer.later _ (invisible n g a b u)
  rw [land]
  have k := alarm (value n g a b u) (Jump.positive g) false
  rw [Jump.valid,Bool.xor_false,toggle,if_neg (by decide),Nat.xor_zero] at k
  exact k

theorem reports : (∃t,Pair (initial n g a b u) 0 t) ↔ Quick.Program.value g a b=true :=
  (generated n g a b u).report

theorem first (t : Nat) : FirstPair (initial n g a b u) 0 t ↔
    Quick.Program.value g a b=true ∧ t=date n :=
  (generated n g a b u).first

theorem silence : Quiet (initial n g a b u) ↔ Quick.Program.value g a b=false :=
  (generated n g a b u).silent

theorem recurring (h : Quick.Program.value g a b=false) (k : Nat) :
    let x := initial n g a b u
    let d := date n+10*(k+1)
    let r := Quick.nand (run x (d+1) 3) (run x (d+1) 4)
    run x (d+7) 2=r ∧ run x (d+8) 1=(!r) ∧ run x (d+8) 2=r := by
  obtain ⟨_,y,r,e⟩ := (generated n g a b u).2 h
  dsimp only
  simp only [Nat.add_assoc,run_add (initial n g a b u) (date n),e]
  exact Quick.Decade.live r k

theorem struck (r : Quick.Decade.Rail) (z : Nat) :
    strike (packed r z)=packed r (toggle true z) := by
  funext i
  by_cases v : i≤0
  · rw [strike,if_neg (by omega),packed,packed,if_pos v,if_pos v]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [strike,Quick.Decade.east,Quick.Decade.east,toggle,if_pos rfl,Nat.testBit_xor,
    show 32=2^5 by decide,Nat.testBit_two_pow]
  split
  · next e => simp [show j=5 by omega]
  next e => simp [show ¬5=j by omega,show ¬j=5 by omega]

theorem diagnostic :
    Answer (strike (run (initial n g a b u) (time n))) 10 (!Quick.Program.value g a b) := by
  rw [land,struck]
  have k := alarm (value n g a b u) (Jump.positive g) true
  rw [Jump.valid,Bool.xor_true] at k
  exact k


end Flight

end Rule30.Copper.GuardOctave
