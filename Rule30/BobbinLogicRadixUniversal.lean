import Rule30.BobbinLogicRadixFull
import Rule30.BobbinLogicEnergyOwner

/-! One data block attains the bound at every earlier date, with
arbitrary initial cursor and arbitrary fixed flanks. No auxiliary
controller or externally chosen cursor sequence is needed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (act below rep)
open Branch (rank)
set_option Elab.async false

variable {w : Tape} {n t : Nat}

theorem Full.cut (h : Full n w) (l : t≤n) (e : rank n=rank t+rank (n-t)) :
    Full t w := by
  intro s g m a
  let y : Tape := List.replicate (n-t) 0
  have f : y.length=n-t := List.length_replicate
  have p := Affine.multiply a (5^rank (n-t))
  have b : act (rep w (m*5^rank (n-t))) (s++y)=s++y := by
    rw [Action.rep.mul,Action.extend,p.1,p.2,←f,Branch.cancel]
  have c := h (s++y) (by rw [List.length_append,g,f];omega) _ b
  rw [e,Nat.pow_add,Nat.mul_comm,Nat.mul_comm m] at c
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) c

def Saturated (T : Nat) (w : Tape) := ∀t,t≤T → Full t w

theorem saturated (T : Nat) : ∃w,Saturated T w := by
  obtain ⟨w,_,h⟩ := build T 0
  exact ⟨w,fun t e => h.cut (by omega) (by unfold rank;omega)⟩

theorem Full.detect {x : Register} (h : Full t x.block) (n d : Nat) :
    (∀i,i≤t → (turns (input x (n+d)) i).write=(turns (input x n) i).write)
      ↔ 5^rank t∣d := by
  constructor
  · intro a
    obtain ⟨s,q,l,c⟩ := Energy.path (input x n) t
    have g : act (input x n).ones s=act (input x (n+d)).ones s :=
      echo c (fun i e => (a i (Nat.le_trans e (Nat.le_of_eq l))).symm)
    simp only [input,Action.rep.add,Action.append] at g
    have p := inject (Action.length ..) g
    exact h _ (by rw [Action.length,Action.length,l]) _ p.symm
  intro z i e
  exact (sharp t d).mpr z |>.earlier e x n

theorem Full.firstHit {x : Register} (h : Full (t+1) x.block) (n d : Nat)
    (p : 5^rank t∣d) :
    (turns (input x (n+d)) (t+1)).write=(turns (input x n) (t+1)).write
      ↔ 5^rank (t+1)∣d := by
  rw [←h.detect (x:=x) n]
  constructor
  · intro e i l
    by_cases b : i=t+1
    · rwa [b]
    exact ((sharp t d).mpr p).earlier (by omega) x n
  exact fun a => a _ (Nat.le_refl _)

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
