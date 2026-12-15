import Rule30.DoubleLiveLiftHold

/-!
One current tap address suffices. The label family and total are
present on the row itself. A transfer uses the current direction
and a finite forward search for the next edge on that single ray.
-/
namespace Rule30.Two.Lift
open Ladder (Field P beat PC program state odd)

def idle (n : Nat) : Config PC := ⟨if odd n then .boost else .grow,n,0⟩

def read (r : Nat → Int) (j : Nat) (x : Row) :=
  let n := mass r j x
  if mode r j x then idle n
  else state n (x (r j)) (left x n (r j) (j-(n+2)))

structure Idle (r : Nat → Int) (x : Row) (j n : Nat) : Prop where
  data : Stored r x n true
  pos : 0<n
  room : n≤j
  spare : n%2=1 → n<j

structure Window (r : Nat → Int) (x : Row) (i n : Nat) (o : Bool) (k : Nat) : Prop where
  data : Stored r x n false
  pos : 0<n
  odd : n%2=1
  short : 2*n<P i
  valid : k≤2*n
  raw : Hold x n (r (level n i)) o k
  mirror : o=true → Hold (slow x n (P i+k-2*n)) n (r (level n i)) false (2*n)

variable {r : Nat → Int} {x : Row} {i j n k t : Nat} {o : Bool}

theorem Idle.readback (h : Idle r x j n) : read r j x=idle n := by
  rw [read,(h.data.read h.room).1,(h.data.read h.room).2,if_pos rfl]

theorem Idle.boost (h : Idle r x j n) (a : n%2=1) :
    Idle r (beat x (inc r x n true)) j (n+1) :=
  ⟨h.data.increment true,by omega,h.spare a,by omega⟩

theorem Idle.grow (h : Idle r x j n) :
    Stored r (beat x (inc r x n false)) (n+1) false := h.data.increment false

theorem Window.readback (h : Window r x i n o k) :
    read r (level n i) x=state n o k := by
  have e := h.data.read (i:=level n i) (by unfold level;omega)
  rw [read,e.1,e.2,if_neg (by decide),h.raw.raw,show level n i-(n+2)=i by unfold level;omega,
    h.raw.read (Nat.lt_of_le_of_lt h.valid h.short)]

theorem Window.test (h : Window r x i n o k)
    (t : (read r (level n i) x).pc=.drain ∨ ∃ b, (read r (level n i) x).pc=.back b) :
    flag x n (r (level n i))=decide
      ((if o then (read r (level n i) x).x else (read r (level n i) x).y)=0) := by
  rw [h.readback] at t ⊢
  rw [h.raw.zero.1]
  cases o with
  | false =>
    by_cases p : k%2=1
    · simp [state,Ladder.odd,p] at t
    simp [state];omega
  | true =>
    have v := h.valid
    have a : k≠Ladder.high n := by unfold Ladder.high;omega
    have b : k≠2*n+1 := by omega
    by_cases p : k%2=1
    · simp [state,Ladder.odd,p,a,b] at t
    simp [state,a,b];omega

theorem Window.start (d : Stored r x n false) (p : 0<n) (b : n%2=1)
    (l : 2*n<P i) (a : Hold x n (r (level n i)) true (2*n)) :
    Window r x i n true (2*n) := by
  refine ⟨d,p,b,l,Nat.le_refl _,a,?_⟩
  intro _
  rw [Nat.add_sub_cancel]
  exact complement d.field a

theorem Idle.launch (h : Idle r x j n) (a : n%2≠1)
    (u : Gate r (beat x (inc r x n false)) j (n+1) i t) :
    Window r (slow (beat x (inc r x n false)) (n+1) t) i (n+1) true (2*(n+1)) :=
  Window.start (h.grow.fixed _) (by omega) (by omega) u.2.2.1 u.2.2.2

theorem Window.move (h : Window r x i n o (k+1)) :
    Window r (slow x n 1) i n o k := by
  have b := h.short
  have l := h.valid
  refine ⟨h.data.fixed _,h.pos,h.odd,h.short,by omega,?_,?_⟩
  · simpa only [Nat.succ_sub_one] using h.raw.forward 1 (by omega)
  intro a
  rw [←slow_add,show 1+(P i+k-2*n)=P i+(k+1)-2*n by omega]
  exact h.mirror a

theorem Window.reverse (h : Window r x i n true 0) :
    let d := P i-2*n
    0<d ∧ Window r (slow x n d) i n false (2*n) ∧
      slow x n d (r (level n i))=slow x n 1 (r (level n i)) ∧
      slow x n d (r (level n i))=false := by
  have b := h.short
  have g : Hold (slow x n (P i-2*n)) n (r (level n i)) false (2*n) := h.mirror rfl
  exact ⟨by omega,⟨h.data.fixed _,h.pos,h.odd,h.short,Nat.le_refl _,g,fun t => by contradiction⟩,
    g.raw.trans h.raw.zero.2.symm,g.raw⟩

def unlock (n : Nat) := stride n+P (n+1)

theorem Window.rise (h : Window r x i n false 0) :
    slow x n 1 (r (level n i))=true ∧ Idle r (beat x (unlock n)) (level n i) n := by
  rw [unlock,Ladder.combine]
  have d := (h.data.fixed 1).switch
  rw [slow,Nat.mul_one] at d
  exact ⟨h.raw.zero.2,d,h.pos,by unfold level;omega,by unfold level;omega⟩

end Rule30.Two.Lift
