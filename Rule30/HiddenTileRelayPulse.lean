import Rule30.HiddenTileRelay

/-!
At each passage an intermediate Rule 30 cell is high exactly on a one.
Ten ticks later a second location contains the bit. A separate diagnostic
run changing just the intermediate cell tests the physical dependence.
-/
namespace Rule30.HiddenTile.Relay
open Ruler (frame)

def put (x : Row) (j : Int) (c : Bool) : Row :=
  fun i => if i=j then c else x i

def change (p : Nat) (c : Bool) := p ^^^ (((p.testBit 60 ^^ c).toNat) <<< 60)

theorem bit (p i : Nat) (c : Bool) :
    (change p c).testBit i = if i=60 then c else p.testBit i := by
  by_cases e : i=60
  · subst i
    simp only [change,Nat.testBit_xor,Nat.testBit_shiftLeft]
    cases g : p.testBit 60 <;> cases c <;> rfl
  rw [if_neg e,change,Nat.testBit_xor,Nat.testBit_shiftLeft]
  by_cases l : i<60
  · simp [show ¬60≤i by omega]
  simp [Nat.testBit_bool_to_nat,show i-60≠0 by omega]

def play (p : Nat) : Nat → Nat
  | 0 => p
  | u+1 => tick (play p u)

theorem evolve {x : Row} {j : Int} {k p : Nat} (h : Strip x j k p) (t : Nat) :
    Strip (frame x t) j (k-2*t) (play p t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    rw [show k-2*(t+1)=k-2*t-2 by omega]
    exact ih.next

theorem edit {x : Row} {j : Int} {k p : Nat} (h : Strip x j k p) (c : Bool) :
    Strip (put x (j+60) c) j k (change p c) := by
  intro i hi
  rw [put,bit,h i hi]
  by_cases e : i=60
  · rw [if_pos e,if_pos (by omega)]
  rw [if_neg e,if_neg (by omega)]

set_option maxHeartbeats 5000000 in
theorem check : ∀ b, ∀ i : Fin (table b 24).count,
    68≤(table b 24).width i.val ∧
    ((table b 24).value i.val).testBit 60=b ∧
    ∀ c, (play (change ((table b 24).value i.val) c) 10).testBit 47=(b && c) := by
  decide +kernel

def Transfer (x : Row) (t : Nat) (j : Int) (b : Bool) :=
  run x (t+24) (j+6)=b ∧ run x (t+34) (j+3)=b ∧
  ∀ c, run (put (run x (t+24)) (j+6) c) 10 (j+3)=(b && c)

theorem serve {x : Row} {j : Int} {t : Nat} {a : Data} (h : Warm (frame x t) j a) :
    Transfer x t (j+t) (a 0) := by
  obtain ⟨i,hi,p⟩ := (h.strip 24 (by decide)).2
  rw [←Ruler.add] at p
  let s := j+↑t-54
  have g : Strip (run x (t+24)) s ((table (a 0) 24).width i) ((table (a 0) 24).value i) := by
    intro k hk
    have z := p k hk
    rw [frame,show j-78+↑k+↑(t+24)=s+↑k by unfold s;omega] at z
    exact z
  obtain ⟨l,v,e⟩ := check (a 0) ⟨i,hi⟩
  dsimp only at l v e
  have old : run x (t+24) (j+↑t+6)=a 0 := by
    rw [show j+↑t+6=s+↑(60:Nat) by unfold s;omega,g _ (by omega),v]
  have test (c : Bool) : run (put (run x (t+24)) (j+↑t+6) c) 10 (j+↑t+3)=(a 0 && c) := by
    have z := (evolve (edit g c) 10) 47 (by omega)
    rw [frame,e c,show s+60=j+↑t+6 by unfold s;omega,
      show s+↑(47:Nat)+↑(10:Nat)=j+↑t+3 by unfold s;omega] at z
    exact z
  refine ⟨old,?_,test⟩
  have eq : put (run x (t+24)) (j+↑t+6) (a 0)=run x (t+24) := by
    funext k
    rw [put]
    split
    · subst k;exact old.symm
    rfl
  have z := test (a 0)
  rw [eq,←run_add,Bool.and_self] at z
  exact z

theorem Installed.pulse {x : Row} {j : Int} {a : Data} (h : Installed x j a) (n : Nat) :
    Transfer x (68*(n+1)) (j+68-10*n) (a n) := by
  have u := h.wake.travel n
  rw [←Ruler.add,show 68+68*n=68*(n+1) by omega] at u
  have z := serve u
  rw [show j-78*↑n+↑(68*(n+1))=j+68-10*↑n by omega,Nat.zero_add] at z
  exact z

end Rule30.HiddenTile.Relay
