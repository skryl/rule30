import Rule30.PentaTollSwiftWakeProbe

/-!
After the first nonzero test, the two low cells decrement modulo
four every two ticks. The generated enable returns unchanged on
those dates. On the intervening ticks it is combined with the
current counter's nonzero bit. Isolating the generated enable in
the first update reverses every future report opportunity.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach.Probe
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {x y : Row} {a b c : Bool} {t : Nat}

theorem held (h : Mark x) : Ruler.frame x 2 (-2)=x (-2) := by
  rw [show 2=1+1 by decide,step x 1,show (-2:Int)+1= -1 by decide,
    show (-2:Int)+2=0 by decide,h.one.2.2.2,h.one.2.2.1,once,
    show (-2:Int)+1= -1 by decide,show (-2:Int)+2=0 by decide]
  cases x (-2) <;> cases x (-1) <;> cases x 0 <;> decide

theorem Ready.memory (h : Ready x a b c) (m : Nat) :
    Ruler.frame x (1+2*m) (-2)=latch a b c := by
  induction m with
  | zero => exact h.first.1
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Ruler.add,
      held (x:=Ruler.frame x (1+2*m)) (by rw [Ruler.add];exact h.first.2.2.2.shift m),ih]

theorem Ready.countdown (h : Ready x a b c) (m : Nat) :
    adjacent x (1+2*m)=(3-count a b+3*m)%4 := by
  have e := (Stream.value h.first.2.2.2 m).2
  rw [adjacent,adjacent,Ruler.origin,h.first.2.1,h.first.2.2.1] at e
  rw [adjacent,Ruler.add,e]
  cases a <;> cases b <;> rfl

theorem Ready.gate (h : Ready x a b c) (m : Nat) :
    Ruler.frame x (1+2*m+1) (-2)=
      (latch a b c ^^ decide (adjacent x (1+2*m)≠0)) := by
  rw [step,show (-2:Int)+1= -1 by decide,show (-2:Int)+2=0 by decide,h.memory,adjacent]
  cases Ruler.frame x (1+2*m) 0 <;> cases Ruler.frame x (1+2*m) (-1) <;> rfl

theorem Ready.opposite (h : Ready x a b c) (g : Ready y a b (!c)) :
    Rightmost y x (-2) := by
  have u := h.2.2
  have v := g.2.2
  simp only [cells,Prod.mk.injEq] at u v
  constructor
  · rw [u.1,v.1];simp
  intro i l
  by_cases e : i= -1
  · rw [e,u.2.1,v.2.1]
  by_cases e : i=0
  · rw [e,u.2.2.1,v.2.2.1]
  by_cases e : i=1
  · rw [e,u.2.2.2.1,v.2.2.2.1]
  by_cases e : i=2
  · rw [e,u.2.2.2.2,v.2.2.2.2]
  by_cases e : i=3
  · rw [e,h.1,g.1]
  rw [h.2.1 i (by omega),g.2.1 i (by omega)]

theorem Ready.swapped (h : Ready x a b c) (v : Rightmost y (run x t) (↑t-2)) (u : Nat) :
    Alarm (run y u) (↑(t+u:Nat)) ↔ latch a b c=true ∧ beat a b (t+u) := by
  let z := board a b (!c) []
  have f : Ready z a b (!c) := ready _ _ _ _
  have g := (h.opposite f).after t
  rw [show (-2:Int)+↑t=↑t-2 by omega] at g
  have same (i : Int) (l : ↑t-2≤i) : y i=run z t i := by
    by_cases e : i=↑t-2
    · rw [e]
      exact (show ∀ a b c : Bool,a≠c → b≠c → a=b by decide) _ _ _ v.1 g.1
    exact (v.2 i (by omega)).trans (g.2 i (by omega)).symm
  have later (i : Int) (l : ↑(t+u:Nat)-2≤i) : run y u i=run z (t+u) i := by
    rw [run_add]
    exact light_cone (fun j b _ => same _ (by omega))
  have rev : latch a b (!c)=(!latch a b c) := by
    cases a <;> cases b <;> cases c <;> decide
  rw [Alarm,later _ (by omega),later _ (by omega),later _ (by omega),←Alarm,
    f.alarm,rev,Bool.not_eq_false']

theorem Ready.afterFirst (h : Ready x a b c) (u : Nat) :
    Alarm (run (flip (run x 1) (-1)) u) (↑(1+u:Nat)) ↔
    latch a b c=true ∧ beat a b (1+u) := by
  have g := Stream.single (run x 1) (-1)
  exact h.swapped (t:=1)
    (by rw [show (↑(1:Nat):Int)-2= -1 by decide];exact ⟨g.1,fun i l => g.2 i (by omega)⟩) u

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach.Probe
