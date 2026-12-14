import Rule30.FourFresh

/-!
The incoming borrow is active on just one of the four subtractions
of the higher stream. A single-site change at its last preceding
write can affect all later answers of that subtraction.
-/
namespace Rule30.Four
open Diamond (Digits borrow)
open Diagonal.Packets.Ground (right)
open Forward (put)

theorem active (u v : Bool) (p : Digits) (k : Nat) :
    right (seed u v p) (mark u v k+6) (addr k)=(p k ^^ borrow p true k) := by
  have z : low u v+1≤4 := by cases u <;> cases v <;> decide
  have h := high u v p k (low u v+1) z
  rw [decide_eq_true (Nat.lt_succ_self _),Bool.true_and] at h
  rw [show mark u v k+6=clock k+date (low u v+1) by
    rw [marked,date,if_neg (by omega)];omega,h]

theorem held (u v : Bool) (p : Digits) (k : Nat) :
    right (seed u v p) (mark u v k) (addr k)=
      right (seed u v p) (clock k+date (low u v)) (addr k) := by
  rw [(refreshed u v p k).2,high _ _ _ _ _ (by cases u <;> cases v <;> decide)]
  simp

def trial (u v : Bool) (p : Digits) (k : Nat) (x : Bool) :=
  put (run (seed u v p) (mark u v k)) (cell u v k) x

theorem route (u v : Bool) (p : Digits) (k : Nat) (x : Bool) :
    let r := trial u v p k x
    let c := borrow p true k
    let t := mark u v k
    right r 6 (cell u v k)=(x ^^ c) ∧
    right r 87 (edge (k+1)+4+↑t)=(!(c && !x)) ∧
    right r 330 (addr (k+1)+↑t)=(p (k+1) ^^ (c && !x)) := by
  let q := Twice.alter p k x
  have e : borrow q true k=borrow p true k := Twice.borrow_at _ _ _
  have a := active u v q k
  have b := incoming u v q (k+1)
  have z := active u v q (k+1)
  have f : q k=x := by simp [q,Twice.alter]
  have g : q (k+1)=p (k+1) := by simp [q,Twice.alter]
  have y : borrow q true (k+1)=(borrow p true k && !x) := by
    rw [Twice.carry_step,e,f];rfl
  rw [f,e] at a
  rw [y] at b
  rw [y,g] at z
  dsimp only [trial,right]
  rw [← replace,← run_add,← run_add,← run_add]
  have t : mark u v k+87=time u v (k+1) := by unfold mark time clock;omega
  have s : mark u v k+330=mark u v (k+1)+6 := by unfold mark time clock;omega
  rw [t,s,cell,
    show addr k+↑(mark u v k)+↑(6:Nat)=addr k+↑(mark u v k+6:Nat) by omega,
    show edge (k+1)+4+↑(mark u v k)+↑(87:Nat)=index u v (k+1) by unfold index;omega,
    show addr (k+1)+↑(mark u v k)+↑(330:Nat)=addr (k+1)+↑(mark u v (k+1)+6:Nat)
      by omega]
  exact ⟨a,b,z⟩

private theorem steady (k : Nat) : borrow Twice.zeros true k=true := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Twice.carry_step,ih];rfl

theorem downstream (u v : Bool) (k i : Nat) (h : k<i) (x : Bool) :
    let r := trial u v Twice.zeros k x
    let t := clock (i-k)
    let j := addr i+↑(mark u v k)
    right r t j=false ∧ right r (t+6) j=(!x) := by
  let q := Twice.alter Twice.zeros k x
  have b (n : Nat) (hn : k<n) : borrow q true n=(!x) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases eq : n=k
      · rw [eq,Twice.carry_step,show borrow q true k=borrow Twice.zeros true k from
          Twice.borrow_at _ _ _,steady,show q k=x by simp [q,Twice.alter],
          Twice.carry,Bool.true_and]
      rw [Twice.carry_step,ih (by omega),show q n=false by simp [q,Twice.alter,Twice.zeros,eq],
        Twice.carry];simp
  have a := (refreshed u v q i).2
  have z := active u v q i
  have f : q i=false := by simp [q,Twice.alter,Twice.zeros,show i≠k by omega]
  rw [f] at a
  rw [f,b i h,Bool.false_xor] at z
  dsimp only [trial,right]
  rw [← replace,← run_add,← run_add]
  have e : mark u v k+clock (i-k)=mark u v i := by unfold mark time clock;omega
  rw [e,show mark u v k+(clock (i-k)+6)=mark u v i+6 by omega,
    show addr i+↑(mark u v k)+↑(clock (i-k))=addr i+↑(mark u v i) by omega,
    show addr i+↑(mark u v k)+↑(clock (i-k)+6:Nat)=addr i+↑(mark u v i+6:Nat)
      by omega]
  exact ⟨a,z⟩

end Rule30.Four
