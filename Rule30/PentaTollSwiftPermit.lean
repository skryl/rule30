import Rule30.PentaTollSwiftPipe

/-! Static admissions. A root ends in two base-nine digits 2,2.
Else a pickup is eligible only at the parent's selected trit and
only if that parent has a synchronizing marker. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
set_option Elab.async false
variable {α : Type} (c : Code α)

def permit (j : Nat) := decide (j%81=20 ∨
  (c.age (j/9)≤c.depth ∧ j%3=c.tritAt (j/9)))

/-- The side trit uses one digit less than the full decoder.
On the last bit of the frame it always asks for an end. -/
theorem last {j : Nat} (h : c.depth≤c.age j) : c.tritAt j=2 := by
  rw [tritAt]
  split
  · rw [side,List.getElem?_eq_none (by rw [c.width];exact h)]
    rfl
  rfl

theorem tritLocal : Local (c.depth+1+c.depth) c.tritAt := by
  intro j i
  have a := (Local.distanceLocal (c.depth+1)).extend
    (show c.depth+1≤c.depth+1+c.depth by omega) j i
  change c.age (j+_)=c.age j at a
  by_cases l : c.depth≤c.age j
  · rw [c.last (by omega),c.last l]
  have s : c.start (j+9^(c.depth+1+c.depth)*i)=c.start j := by
    rw [start,a]
    exact (c.headerLocal.skip (c.age j)).extend
      (show c.depth+2+c.age j≤c.depth+1+c.depth by omega) j i
  rw [tritAt,tritAt,a,side,side,s,a]

theorem permitPeriod (j i : Nat) : c.permit (j+c.period*i)=c.permit j := by
  have t := c.tritLocal.trim j i
  rw [show c.depth+1+c.depth+1=c.window by unfold window;omega] at t
  have a := (Local.distanceLocal (c.depth+1)).trim.extend
    (show c.depth+1+1≤c.window by unfold window;omega) j i
  have m : Local 2 (fun j => j%81) := by intro j i;dsimp only;omega
  have b := m.extend (show 2≤c.window by unfold window;omega) j i
  have f := Local.trit.extend (show 1≤c.window by unfold window;omega) j i
  dsimp only at t a b f
  rw [permit,permit,period,b,f,age,age,a,t]

theorem initialLow (j : Nat) (l : j<18) : c.permit j=false := by
  have z (n k : Nat) (u : k<2) : distance n k=n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => rw [distance,if_neg (by omega),ih _ (by omega)]
  rw [permit,age,z _ _ (by omega),decide_eq_false_iff_not]
  omega

theorem allowsRoot (a : α) (i : Nat) : c.permit (c.period*i+c.root a)=true := by
  rw [Nat.add_comm,c.permitPeriod,permit,decide_eq_true_eq]
  exact .inl (by unfold root;omega)

theorem admits (n k t : Nat) (l : t<3) :
    c.permit (c.period*n+3*k+t)=true ↔
      (3*k+t)%81=20 ∨ (c.age (k/3)≤c.depth ∧ t=c.tritAt (k/3)) := by
  rw [Nat.add_assoc,Nat.add_comm,c.permitPeriod,permit,decide_eq_true_eq,
    show (3*k+t)/9=k/3 by omega,show (3*k+t)%3=t by omega]

theorem marked {j : Nat} (a : c.permit j=true) : c.age j≤c.depth := by
  by_cases z : j%3=2
  · rw [c.endAge z];exact Nat.zero_le _
  rw [permit,decide_eq_true_eq] at a
  obtain b|⟨b,d⟩ := a
  · omega
  have s : c.age (j/9)<c.depth := by
    apply Nat.lt_of_not_ge
    intro h
    exact z (d.trans (c.last h))
  rw [age,distance,if_neg z,shorter (d:=c.depth) (j:=j/9) b]
  exact s

theorem atMostOne {n k a b : Nat} (u : a<3) (v : b<3)
    (h : c.permit (c.period*n+3*k+a)=true)
    (g : c.permit (c.period*n+3*k+b)=true) :
    a=b ∨ (3*k+2)%81=20 := by
  rw [c.admits _ _ _ u] at h
  rw [c.admits _ _ _ v] at g
  omega

def listen (u : Nat → Bool) (j : Nat) := c.permit j && u j

/-- No condition at all is imposed on the eastern samples at shut slots. -/
structure Tests (w : List α) (u v : Nat → Bool) : Prop where
  initial : ∀i (l : i<w.length),∀t,t<c.period → c.permit (c.period*i+t)=true →
    (u (c.period*i+t)=true ↔ t=c.root w[i])
  copy : ∀k t,t<3 → c.permit (c.period*w.length+3*k+t)=true →
    (u (c.period*w.length+3*k+t)=true ↔ t=c.tritAt (k/3) ∧ v k=true)

variable {c} {w : List α} {u v : Nat → Bool}

theorem Tests.route (t : c.Tests w u v)
    (active : ∀k,v k=true → c.listen u (k/3)=true) : c.Pipe w (c.listen u) v := by
  constructor
  · intro i l j h
    rw [listen,Bool.and_eq_true]
    constructor
    · exact fun a => (t.initial _ l j h a.1).mp a.2
    intro b
    have r : c.permit (c.period*i+j)=true := by rw [b,c.allowsRoot]
    exact ⟨r,(t.initial _ l j h r).mpr b⟩
  intro k j l
  rw [listen,Bool.and_eq_true]
  constructor
  · exact fun a => (t.copy k j l a.1).mp a.2
  intro b
  have m := active k b.2
  rw [listen,Bool.and_eq_true] at m
  have a := (c.admits w.length k j l).mpr (.inr ⟨c.marked m.1,b.1⟩)
  exact ⟨a,(t.copy k j l a).mpr b⟩

end Rule30.Penta.Toll.Swift.Nine.Code
