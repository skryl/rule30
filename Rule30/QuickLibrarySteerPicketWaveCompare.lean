import Rule30.QuickLibrarySteerPicketWaveRun

namespace Rule30.Quick.Seven.Library.Steer.Picket.Wave
open Vault Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Change exactly one passing low on a separate copy. Each of
the thirteen possibilities prevents every later alarm. -/

def flip (x : Row) (j : Nat) : Row :=
  fun i => x i ^^ decide (i=7*j+2)

def edited (x : Row) (j : Nat) := flip (run x (4*start j)) j

def word (j : Nat) := evolve (data true false) (4*start j) ^^^
  2^(658+7*j-4*start j)

def keeper (j : Nat) :=
  ([(0,0),(0,7),(0,5),(0,31),(2,6),(2,15),(3,15),(5,6),
    (4,27),(6,15),(8,6),(8,15),(10,7),(11,6)] : List (Nat × Nat))[j]?.getD (0,0)

private def cutTest (j : Nat) :=
  let r := (keeper j).1
  let n := (keeper j).2
  let p := 658+7*r-4*start j
  decide (r<j ∧ 4*start j≤656 ∧ 4*n+2≤p ∧ p+4*n+45≤1360-8*start j) &&
    trace true n p (word j)

set_option maxHeartbeats 60000000

private theorem cuts : ∀j : Fin 13,cutTest (j.val+1)=true := by decide +kernel

variable {x : Row} {j : Nat}

theorem Board.editedData (h : Board x true false) (l : 4*start j≤656) :
    Has (edited x j) (-656+↑(4*start j:Nat)) (1360-8*start j) (word j) := by
  have q := h.packed.after (m:=1360-8*start j) (4*start j) (by omega)
  intro i z
  rw [word,Nat.testBit_xor,q _ z,Nat.testBit_two_pow,edited,flip]
  congr 1
  simp only [decide_eq_decide]
  omega

theorem Board.low (h : Board x true false) (u : j≤13) :
    run x (4*start j) (7*j+2)=false := by
  have q := (arrive h u).2
  rw [align,atStation,show (2:Int)+7*j=7*j+2 by omega] at q
  exact q

theorem Board.editedHead (h : Board x true false) (u : j≤13) :
    Prefix (edited x j) (7*j+2) := by
  have q := (placed (h.initial u)).returns (arrive h u).1
  rw [align] at q
  intro i l
  rw [edited,flip,decide_eq_false (by omega : i≠7*j+2),Bool.xor_false]
  exact unplace q _ l

theorem cut (h : Board x true false) (l : 1≤j) (u : j≤13) : silent (edited x j) := by
  have a := cuts ⟨j-1,by omega⟩
  simp only [show j-1+1=j by omega,cutTest,Bool.and_eq_true,decide_eq_true_eq] at a
  have p : Prefix (edited x j) (7*(keeper j).1+2) := fun i e => h.editedHead u i (by omega)
  apply protect p
  exact traced (placed p) (shifted (h.editedData a.1.2.1) (by omega))
    a.1.2.2.1 a.1.2.2.2 a.2

def observe (x : Row) (j t : Nat) : Bool :=
  if t<4*start j then run x t 0 else run (edited x j) (t-4*start j) 0

theorem quietAfterEdit (h : Board x true false) (l : 1≤j) (u : j≤13) (t : Nat) :
    observe x j t = beat t := by
  rw [observe]
  split
  · rename_i z
    have q := (arrive h u).1
    have p : quiet x (start j) := by
      intro n e
      have r := (placed (h.initial u)).returns (n:=n) (fun i b => q i (by omega))
      rw [align] at r
      exact unplace r 2 (by omega)
    exact Head.beats (fun i w => h.pre i (by omega)) p _ (by omega)
  rename_i z
  have p : Head (edited x j) := fun i w => h.editedHead u i (by omega)
  rw [p.beats (n:=t+1) (fun n _ => cut h l u n) _ (by omega),beat,beat,
    show (t-4*start j)%4=t%4 by omega]

theorem suppressed (h : Board x true false) (l : 1≤j) (u : j≤13) (t : Nat) :
    ¬(observe x j t=true ∧ observe x j (t+1)=false ∧ observe x j (t+2)=true) := by
  intro p
  have a := p.1
  have b := p.2.2
  rw [quietAfterEdit h l u,beat] at a b
  have e := clean ⟨t%4,by omega⟩
  simp only [beat,Nat.mod_mod,show (t%4+2)%4=(t+2)%4 by omega] at e
  exact e ⟨a,b⟩

end Rule30.Quick.Seven.Library.Steer.Picket.Wave
