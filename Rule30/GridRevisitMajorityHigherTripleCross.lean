import Rule30.GridRevisitMajorityHigherTripleSwitch

/-!
Two separate rightmost differences. A high-memory cell can be
changed at contact, or a literal at initialization. On both branches,
it reaches the fixed station two ticks after the instruction choice.
The diagnostic repair restores the same failed bit on either input.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Triple
set_option Elab.async false

structure Cross (x y z w : Row) (i : Int) : Prop where
  signal : Rightmost x y (i+1)
  signal' : Rightmost z w (i+1)
  data : Rightmost x z (i-2)
  data' : Rightmost y w (i-2)

def changeBit (x : Row) (p : Int) := put x p (!x p)

variable {x y z w : Row} {i p q : Int} {t u s : Nat} {b : Bool}

theorem changedBit (x : Row) (p : Int) : Rightmost x (changeBit x p) p := by
  constructor
  · simp [changeBit,put]
  intro i h
  rw [changeBit,put,if_neg (by omega)]

theorem restoreBoth (g : Rightmost x z q) (l : q<p) (b : Bool) :
    Rightmost (put x p b) (put z p b) q := by
  constructor
  · rw [put,put,if_neg (by omega),if_neg (by omega)]
    exact g.1
  intro j e
  rw [put,put,g.2 _ e]

theorem Cross.after (h : Cross x y z w i) (s : Nat) :
    Cross (run x s) (run y s) (run z s) (run w s) (i+↑s) := by
  have u := h.signal.after s
  have v := h.signal'.after s
  have a := h.data.after s
  have d := h.data'.after s
  rw [show i+1+↑s=i+↑s+1 by omega] at u v
  rw [show i-2+↑s=i+↑s-2 by omega] at a d
  exact ⟨u,v,a,d⟩

theorem Cross.control (h : Cross x y z w i) :
    keep x i=(!keep y i) ∧ keep x i=keep z i ∧ keep y i=keep w i := by
  rw [keep_eq,keep_eq,keep_eq,keep_eq,
    h.data.2 (i+1) (by omega),h.data'.2 (i+1) (by omega)]
  exact ⟨(by decide : ∀a c : Bool,a≠c → (!a)=(!(!c))) _ _ h.signal'.1,rfl,rfl⟩

theorem Cross.arrives (h : Cross x y z w i) :
    (∀s<2,run x s i=run z s i ∧ run y s i=run w s i) ∧
      run x 2 i≠run z 2 i ∧ run y 2 i≠run w 2 i := by
  refine ⟨fun s l => ⟨(h.data.after s).2 _ (by omega),(h.data'.after s).2 _ (by omega)⟩,?_⟩
  have a := h.data.after 2
  have d := h.data'.after 2
  rw [show i-2+↑(2:Nat)=i by omega] at a d
  exact ⟨a.1,d.1⟩

/-- Starting from the failed row, compare the actual trigger, its
repair, the extra operand change, and the combination. -/
theorem Arrival.cut (g : Arrival x t p b u) (h : Rightmost (run x t) z (p-3)) :
    Cross (run x t) (repair x t p b) z (put z p b) (p-1) := by
  have a : Rightmost (run x t) (repair x t p b) p := by
    have d := g.front 0
    simpa only [Nat.add_zero,Int.natCast_zero,Int.add_zero,run,repair] using d
  have c : z p=(!b) := (h.2 p (by omega)).symm.trans g.active
  have d : Rightmost z (put z p b) p := by
    refine ⟨?_,fun i e => (if_neg (by omega : i≠p)).symm⟩
    rw [put,if_pos rfl,c]
    simp
  refine ⟨?_,?_,?_,?_⟩
  · rwa [show p-1+1=p by omega]
  · rwa [show p-1+1=p by omega]
  · rwa [show p-1-2=p-3 by omega]
  rw [show p-1-2=p-3 by omega]
  exact restoreBoth h (by omega) _

def extra (x : Row) (s u t : Nat) :=
  run (changeBit (run x s) (↑s-↑u-3)) (t-s)

theorem Arrival.second (g : Arrival x t p b u) (e : s≤t) :
    Rightmost (run x t) (extra x s u t) (p-3) := by
  have a := (changedBit (run x s) (↑s-↑u-3)).after (t-s)
  rwa [←run_add,show s+(t-s)=t by omega,
    show ↑s-↑u-3+↑(t-s:Nat)=p-3 by rw [g.coordinate];omega] at a

theorem Arrival.cross (g : Arrival x t p b u) (e : s≤t) (n : Nat) :
    let z := extra x s u t
    let d := u-t+n+1
    Cross (run x (u+n+1)) (run (repair x t p b) d)
      (run z d) (run (put z p b) d) ↑n := by
  have a := (g.cut (g.second e)).after (u-t+n+1)
  have l := g.ready
  rwa [←run_add,show t+(u-t+n+1)=u+n+1 by omega,
    show p-1+↑(u-t+n+1:Nat)=↑n by rw [g.coordinate];omega] at a

end Rule30.Grid.Revisit.Majority.Higher.Triple
