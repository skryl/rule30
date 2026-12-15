import Rule30.DoubleLiveLadderRead

/-!
The write selects one of three actions. Hold on a nonzero test
or an increment. A falling edge reverses the transfer on the
same tap. A rising edge admits a new tap whose physical unary
word has two additional beads. The choice of a qualifying tap
and wait never affects the decoded source instruction.
-/
namespace Rule30.Two.Ladder

def Ready (r : Nat → Int) (x : Row) (i : Nat) := ∃ n o k, Window r x i n o k

def Gate (r : Nat → Int) (x : Row) (i n : Nat) :=
  n≤i ∧ high n<P i ∧ Flat x (r i) true (high n) ∧
    Unary r i (beat x (high n+P i)) n

def Raise (r : Nat → Int) (x : Row) (lo n i t : Nat) :=
  lo<i ∧ 0<t ∧ t≤2*P i*(2^(n+1)) ∧ Gate r (beat x t) i n

def Route (r : Nat → Int) (x : Row) (i j t : Nat) :=
  if flag x (r i) then
    if x (r i) then
      let n := total r i (beat x (P i))
      j=i ∧ t=P i-2*n
    else Raise r x i (total r i x+2) j t
  else j=i ∧ t=1

variable {r : Nat → Int} {i j n k t : Nat} {x : Row} {o : Bool}

theorem Field.raise (h : Field r x) (n lo : Nat) (a : 2≤n) (b : n%2=1) :
    ∃ i t, Raise r x lo n i t := by
  obtain ⟨i,t,e,l,g⟩ := (h.after 1).load n lo a b
  rw [←combine] at g
  exact ⟨i,1+t,e,by omega,by omega,g.room,g.short,g.raw,g.mass⟩

theorem Gate.open (h : Gate r x i n) (f : Field r x) (a : 2≤n) (b : n%2=1) :
    Window r x i n true (high n) := by
  refine ⟨f,a,b,h.1,h.2.1,Nat.le_refl _,h.2.2.1,h.2.2.2,?_⟩
  intro _
  have u := (f.complement h.2.2.1).forward 2 (by unfold high;omega)
  rw [←combine,show high n-2=2*n by unfold high;omega] at u
  rw [show P i+high n-2*n=P i+2 by unfold high;omega]
  exact u

theorem Window.move (h : Window r x i n o (k+1)) : Window r (beat x 1) i n o k := by
  have l := h.valid
  have b := h.short
  unfold high at b
  refine ⟨h.field.after _,h.enough,h.odd,h.room,h.short,by omega,?_,?_,?_⟩
  · simpa only [Nat.succ_sub_one] using h.raw.forward 1 (by omega)
  · rw [←combine,show 1+horizon i o k=horizon i o (k+1) by unfold horizon;split <;> omega]
    exact h.mass
  intro a
  rw [←combine,show 1+(P i+k-2*n)=P i+(k+1)-2*n by omega]
  exact h.mirror a

theorem Window.reverse (h : Window r x i n true 0) :
    let d := P i-2*n
    0<d ∧ Window r (beat x d) i n false (2*n) ∧
      beat x d (r i)=beat x 1 (r i) ∧ beat x d (r i)=false := by
  have b := h.short
  unfold high at b
  have g : Flat (beat x (P i-2*n)) (r i) false (2*n) := h.mirror rfl
  refine ⟨by omega,⟨h.field.after _,h.enough,h.odd,h.room,h.short,Nat.le_refl _,
    g,?_,fun c => by contradiction⟩,g.raw.trans h.raw.zero.2.symm,g.raw⟩
  rw [←combine,show P i-2*n+horizon i false (2*n)=horizon i true 0 by simp [horizon];omega]
  exact h.mass

theorem Window.rise (h : Window r x i n false 0) :
    beat x 1 (r i)=true ∧ total r i x=n ∧ (∃ j t, Raise r x i (n+2) j t) := by
  have e := h.mass.readback h.room
  rw [show horizon i false 0=0 from rfl,beat_zero] at e
  exact ⟨h.raw.zero.2,e,h.field.raise _ i (by omega) (by have := h.odd;omega)⟩

theorem Ready.exists_route (h : Ready r x i) : ∃ j t, Route r x i j t := by
  obtain ⟨n,o,k,h⟩ := h
  cases k with
  | succ k => exact ⟨i,1,by rw [Route,h.raw.zero.1,if_neg (by simp)];exact ⟨rfl,rfl⟩⟩
  | zero =>
    cases o with
    | true =>
      refine ⟨i,P i-2*n,?_⟩
      have e := h.mass.readback h.room
      rw [show horizon i true 0=P i by simp [horizon]] at e
      simp [Route,h.raw.zero.1,h.raw.raw,e]
    | false =>
      obtain ⟨j,t,f⟩ := h.rise.2.2
      exact ⟨j,t,by simpa [Route,h.raw.zero.1,h.raw.raw,h.rise.2.1] using f⟩

theorem Ready.running (h : Ready r x i) : ¬stopped program (read r i x) := by
  obtain ⟨_,_,_,g⟩ := h
  rw [g.readback];exact Ladder.running _ _ _

theorem Ready.law (h : Ready r x i) (u : Route r x i j t) :
    0<t ∧ Ready r (beat x t) j ∧ read r j (beat x t)=step program (read r i x) := by
  obtain ⟨n,o,k,h⟩ := h
  rw [h.readback]
  rw [Route,h.raw.zero.1,h.raw.raw] at u
  cases k with
  | succ k =>
    simp only [Nat.succ_ne_zero,decide_false,Bool.false_eq_true,if_false] at u
    obtain ⟨rfl,rfl⟩ := u
    rw [advance h.enough h.valid]
    exact ⟨by decide,⟨_,_,_,h.move⟩,h.move.readback⟩
  | zero =>
    cases o with
    | true =>
      have e := h.mass.readback h.room
      rw [show horizon i true 0=P i by simp [horizon]] at e
      simp only [decide_true,if_true,e] at u
      obtain ⟨rfl,rfl⟩ := u
      rw [turn]
      exact ⟨h.reverse.1,⟨_,_,_,h.reverse.2.1⟩,h.reverse.2.1.readback⟩
    | false =>
      simp only [decide_true,if_true,Bool.false_eq_true,if_false,h.rise.2.1] at u
      have g := u.2.2.2.open (h.field.after _) (by omega) (by have := h.odd;omega)
      rw [expand h.odd]
      exact ⟨u.2.1,⟨_,_,_,g⟩,g.readback⟩

end Rule30.Two.Ladder
