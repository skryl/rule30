import Rule30.CopperCodaHead

/-! Each positive report requires all three local decisions. These are copies on a separate path from the physical Queue samples. -/
namespace Rule30.Copper.Coda
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)


set_option Elab.async false
open Carillon (pair result translated mark store hit listen date)
open Carillon.Token

open Carillon (change consecutive muted quiet)
variable {s : Stream} {n : Nat}

theorem segment (r : Register) (k i : Nat) (g : k+i≤n+1) :
    r.history (program (deck s n)) k i=r.history (Carillon.program s) k i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Register.history,Register.history,ih (by omega)]
    have v : program (deck s n) (k+i)=Carillon.program s (k+i) := by
      rw [program,deck,if_pos (by omega)]
      rfl
    rw [v]

theorem causal (e : Row) {j : Nat} (b : hit s j) (g : j+20<n) :
    Carillon.Witness (start (deck s n) e) j := by
  have f := (resultAt s n e (Carillon.date j)).mpr ⟨j,b,g,rfl⟩
  refine ⟨f,fun d h => ?_⟩
  have m : period*(j+d+1)+moment (20-d)=Carillon.date j+period := by
    unfold Carillon.date moment period
    omega
  have r : store s (j+d+1)=hot := by
    obtain ⟨a,u,w⟩ := Carillon.contact s b
    rcases h with rfl|rfl|rfl
    · exact a
    · exact u
    exact w
  have t := arrived (deck s n) e (j+d+1)
  rw [before _ _ _ (by omega),r] at t
  refine ⟨m,(Register.cells t.2).2.2,?_,?_⟩
  · intro i l
    rw [←run_add,←Nat.add_assoc,m]
    exact f.2 _ l
  intro q
  have u := consecutive (change t) (20-d) q
  have z := b.1
  rw [segment _ _ _ (by omega),muted _ _ _ (by omega) (by
    intro i l v w
    obtain y|y : i=j+8 ∨ i=j+16 := by omega
    · rw [y];exact b.2.2.1
    rw [y];exact b.2.2.2),mark,Carillon.quiet,if_neg (by omega)] at u
  contradiction

variable {P v : Word} {H : Prop}

theorem witness (P v : Word) (n t : Nat) (f : listen (bench P v n).row t) :
    ∃j,t=Carillon.date j ∧ Carillon.Witness (bench P v n).row j := by
  obtain ⟨j,b,g,rfl⟩ := (echo P v n t).mp f
  rw [show (bench P v n).pin=digits P v from funext (mirrors P v n)] at b
  exact ⟨j,rfl,causal _ b g⟩

theorem sound (h : Track.Latch.Emitter P v H) (n t : Nat)
    (f : listen (bench P v n).row t) : H := by
  obtain ⟨j,b,_,rfl⟩ := (echo P v n t).mp f
  rw [show (bench P v n).pin=digits P v from funext (mirrors P v n)] at b
  exact Carillon.authentic h (safe h).1 (fun _ => false)
    ((Carillon.exact _ _ _).mpr ⟨j,b,rfl⟩)

theorem recovered (h : Track.Latch.Emitter P v H) (m : Nat) :
    (∃n j,∀i,i≤m → Carillon.Witness (bench P v n).row (j+40*i)) ↔ H := by
  constructor
  · rintro ⟨n,j,w⟩
    exact sound h n _ (w 0 (Nat.zero_le _)).1
  intro a
  obtain ⟨j,v⟩ := Carillon.lock h a
  exact ⟨j+40*m+21,j,fun i g => causal _ (Carillon.valid h (safe h) (Carillon.shift v i))
    (by omega)⟩

end Rule30.Copper.Coda
