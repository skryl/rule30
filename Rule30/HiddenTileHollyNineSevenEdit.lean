import Rule30.HiddenTileHollyNineSevenRead

/-! A causal diagnostic. In the recurrent 110 run the first step
writes 1000. Clearing one high cell then leaves the packet for 0000,
including its two appended zeros, on exactly the same control tape. -/
namespace Rule30.HiddenTile.Holly.Home.Nine.Seven

open Ivy.Fifo (line)

def clearHead (x : Row) : Row := fun j => if j=5 then false else x j
def startTime (n : Nat) := 1032108*n
def editTime (n : Nat) := startTime n+36861
def patch (x : Row) (n : Nat) := clearHead (run x (editTime n))
def changed (x : Row) (n t : Nat) :=
  if t<editTime n then run x t else run (patch x n) (t-editTime n)
def alternate (x : Row) (n t : Nat) :=
  ∀u,u<4096 → changed x n (t+u) sensor=beat 0 u
def shifted (f : Feed) (n : Nat) : Feed := fun k => f (n+k)

variable {x y : Row} {f : Feed} {i : Phase} {n t : Nat}

theorem moved (f : Feed) (n : Nat) : supply (shifted f n) 0=supply f n := by
  have e (j u : Nat) : build (shifted f n) j u=build f (n+j) u := by
    induction u generalizing j with
    | zero => rfl
    | succ u ih => rw [build,build,shifted,ih,Nat.add_assoc]
  funext j
  rw [supply,supply,e,Nat.add_zero]

theorem rebased (g : Aligned x f n i) : Aligned x (shifted f n) 0 i := by
  rwa [Aligned,moved]

theorem commonTrace (g : Aligned x f n i) (h : Aligned y f n i) (t : Nat) :
    run x t sensor=run y t sensor :=
  (rebased g).trace (rebased h) t (fun _ _ => Iff.rfl)

theorem commonDetector (g : Aligned x f n i) (h : Aligned y f n i) (t : Nat) :
    detector.fires (run x t) ↔ detector.fires (run y t) := by
  rw [(rebased g).detect,(rebased h).detect]

theorem single (g : Aligned x feed 3 6) :
    x 5=true ∧ Aligned (clearHead x) feed 3 0 := by
  constructor
  · have a := g.word 5 (by decide)
    exact a.symm
  constructor
  · intro j l
    rw [clearHead,if_neg (by omega),g.base _ l]
  intro j l
  change j<8 at l
  have e : ∀r : Fin 8,(data 0).testBit r.val=
      (if (0:Int)+↑r.val=5 then false else (data 6).testBit r.val) := by decide
  rw [clearHead,e ⟨j,l⟩]
  rw [g.word j (by change j<11;omega)]

theorem deck (n : Nat) : supply feed (21*n)=supply feed 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : Repeats feed (21*n) 21 := ⟨by decide,fun j _ => repeats.2 j (by omega)⟩
    rw [Nat.mul_succ,h.same,ih]

theorem labelLap (n : Nat) : Atlas.label books (seed 7) (28*n)=7 := by
  induction n with
  | zero => exact identified _
  | succ n ih =>
    have e : Ivy.Fifo.cursor source (28+28*n)=Ivy.Fifo.cursor source (28*n) := by
      apply Fin.ext
      change (28+28*n)%7=(28*n)%7
      omega
    rw [Nat.mul_succ,Nat.add_comm,Atlas.label,cycle _ (by decide),Atlas.atStep,e]
    exact ih

theorem Loaded.lap (g : Loaded x (seed 7)) (n : Nat) :
    Loaded (run x (startTime n)) (seed 7) := by
  have h := Aligned.after g (3*(28*n))
  rw [computed (valid _),labelLap,Nat.zero_add,orbit,period,
    show 12287*(3*(28*n))=startTime n by unfold startTime;omega,
    Aligned,show 3*(28*n)=21*(4*n) by omega,deck] at h
  rw [Loaded,identified]
  exact h

theorem Loaded.head (g : Loaded x (seed 7)) (n : Nat) :
    run x (editTime n) 5=true ∧ Aligned (patch x n) feed 3 0 := by
  have h := Aligned.after (g.lap n) 3
  rw [orbit,←run_add] at h
  apply single
  exact (show Aligned (run x (editTime n)) feed 3 6 from h)

theorem Loaded.context (g : Loaded x (seed 7)) (n : Nat) :
    (shows (run x (editTime n)) 6 ∧ (books (1:Fin 7)).word 6=[true,false,false,false]) ∧
    (shows (patch x n) 0 ∧ (books (1:Fin 7)).word 0=[false,false,false,false]) := by
  have h := Aligned.after (g.lap n) 3
  rw [orbit,←run_add] at h
  have q : Aligned (run x (editTime n)) feed 3 6 := h
  exact ⟨⟨(observed q 6).mpr rfl,rfl⟩,⟨(observed (g.head n).2 0).mpr rfl,rfl⟩⟩

theorem Loaded.branches (g : Loaded x (seed 7)) (h : Loaded y (seed 5))
    (n t : Nat) : changed x n (startTime n+t) sensor=run y t sensor := by
  by_cases e : t<36861
  · rw [changed,if_pos (by unfold editTime;omega),run_add]
    apply Decidable.byContradiction
    intro z
    have p := (h.losses (g.lap n) (by decide) t).mp (Ne.symm z)
    obtain ⟨k,b,_,a⟩ := p
    have u : limit 5=5 := by decide
    omega
  have a : Aligned (run y 36861) feed 3 0 := Aligned.after h 3
  rw [changed,if_neg (by unfold editTime;omega),
    show startTime n+t-editTime n=t-36861 by unfold editTime;omega,
    commonTrace (g.head n).2 a,←run_add,show 36861+(t-36861)=t by omega]

end Rule30.HiddenTile.Holly.Home.Nine.Seven
