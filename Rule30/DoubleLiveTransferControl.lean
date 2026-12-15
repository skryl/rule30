import Rule30.DoubleLiveTransfer

/-!
Four physical cells recover all eight control labels. A fifth cell
determines the exit and delay. These readings require no instruction
index, previous label, register values or edge location.
-/
namespace Rule30.Two.Transfer
open Double.Live

def select (a b c d : Bool) : PC :=
  if c then
    if b then if d then .drain else .back true
    else if d then .back false else .addX true
  else if b then
    if a || d then .grow else .stop
  else if d then .addY else .addX false

def control (x : Row) := select (x 0) (x (-66)) (x (-67)) (x (-95))

def cue (x : Row) := follow (control x) (x (-121))

private def bits (p q : Bool) : Train := fun n => if n=0 then p else q

private def line (p q r s : Bool) := level (bits p r) (bits q s)

private def stamp (d : Nat) (p q r s : Bool) :=
  let a := fun n => line p q r s (d+n)
  let atSite := fun k => (pack a k).headD false
  select (a 0) (atSite 66) (atSite 67) (atSite 95)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem table :
    stamp 0 true true false false=.drain ∧
    stamp 1 true true false false=.addY ∧
    (∀ p, stamp 2 p true false false=.back (!p)) ∧
    (∀ p, stamp 3 p true false false=.addX (!p)) ∧
    (∀ p r, stamp 59 p false r false=.grow) ∧
    stamp 59 false true true false=.grow ∧
    stamp 59 true true false false=.stop := by decide +kernel

private theorem marked {x : Row} {b c : Train} (h : Fits x b c)
    (d : Nat) (p q r s : Bool) (e : ∀ i≤95, level b c (d+i)=line p q r s (d+i)) :
    control (run x d)=stamp d p q r s := by
  have point (k : Nat) (l : k≤95) :
      run x d (-↑k)=(pack (fun n => line p q r s (d+n)) k).headD false := by
    rw [h.west_at,pack_eq,List.ofFn_succ]
    apply west_congr
    intro i a
    rw [Nat.zero_add]
    exact e i (by omega)
  have a : run x d 0=line p q r s (d+0) := (h.emit d).trans (e 0 (by decide))
  rw [control,a,show (-66:Int)= -↑(66:Nat) by rfl,point 66 (by decide),
    show (-67:Int)= -↑(67:Nat) by rfl,point 67 (by decide),
    show (-95:Int)= -↑(95:Nat) by rfl,point 95 (by decide)]
  rfl

private theorem early (i j n d : Nat) (h : d≤3) (l : n≤last i j) :
    control (run (launch i j n) d)=stamp d (first i j n) true false false := by
  apply marked (fresh i j n)
  intro r a
  by_cases e : (d+r)/64=0
  · simp only [line,level,e,bits,drop,Nat.add_zero,second_at,decide_eq_true l];rfl
  rw [line,level_high _ _ (by omega) (by omega),level_high _ _ (by omega) (by omega)]

private theorem late (i j n : Nat) (h : last i j≤n) :
    control (run (launch i j n) 59)=
      stamp 59 (first i j n) (second i j n) (first i j (n+1)) false := by
  apply marked (fresh i j n)
  intro r a
  by_cases e : (59+r)/64=0
  · simp only [line,level,e,bits,drop,Nat.add_zero];rfl
  by_cases u : (59+r)/64=1
  · simp only [line,level,u,bits,drop,second_at,decide_eq_false (show ¬n+1≤last i j by omega)]
    rfl
  rw [line,level_high _ _ (by omega) (by omega),level_high _ _ (by omega) (by omega)]

variable {s : Config PC} {x : Row}

theorem label (h : Rel s x) : control x=s.pc := by
  obtain ⟨drain,addY,back,addX,grow,oddEnd,evenEnd⟩ := table
  cases h with
  | drain i j n a =>
    have f := early i j n 0 (by decide) (by unfold last;omega)
    rw [first_drain _ _ _ (by omega),decide_eq_true a] at f
    exact f.trans drain
  | addY i j n a =>
    rw [early _ _ _ _ (by decide) (by unfold last;omega),
      first_drain _ _ _ (by omega),decide_eq_true (by omega),addY]
  | back i j k a =>
    rw [early _ _ _ _ (by decide) (by unfold last;omega),
      clock _ _ _ (by omega),back,Bool.not_not]
  | addX i j k a =>
    rw [early _ _ _ _ (by decide) (by unfold last;omega),
      clock _ _ _ (by omega),addX,Bool.not_not]
  | grow i j v a =>
    by_cases z : v=0
    · subst v
      change control (run (launch i j (last i j)) 59)=.grow
      rw [late _ _ _ (by omega),second_at,decide_eq_true (by omega),last,
        first_back,decide_eq_false (by omega),Nat.add_assoc (i+2),
        first_back,decide_eq_true (by omega),oddEnd]
    rw [launch,← run_add,
      show 64*last i j+(59+192*v)=64*(last i j+3*v)+59 by omega,run_add]
    change control (run (launch i j (last i j+3*v)) 59)=.grow
    rw [late _ _ _ (by omega),second_at,decide_eq_false (by omega),grow]
  | stop i j a =>
    rw [late _ _ _ (by omega),second_at,decide_eq_true (by omega),last,
      first_back,decide_eq_true (by omega),Nat.add_assoc (i+2),
      first_back,decide_eq_false (by omega),evenEnd]

theorem advance (h : Rel s x) (g : ¬stopped program s) : Next s x (cue x) := by
  rw [cue,label h]
  exact instruction h g

theorem finished (h : Rel s x) : control x=.stop ↔ (detector false).fires x := by
  rw [label h,halt_signal h,stopped]
  cases s.pc <;> simp [program]

end Rule30.Two.Transfer
