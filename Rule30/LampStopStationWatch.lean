import Rule30.LampStopStationWindow

/-!
Watch just the latch column at site 22, one sample per tick.
Neither of the two eight-sample words can occur while the gate
keeps resetting, or before the decision on the final trial.
-/
namespace Rule30.LampStop.Station.Watch
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Packet Plan.Packed
open Quick.Seven.Library.Steer (Cone.sound)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

/-- In chronological order the readings are 01001000 and 10100010. -/
def sees (x : Row) (s z : Nat) := ∀ j<8,run x (s+j) 22=z.testBit j
def mark (x : Row) (t : Nat) := 7≤t ∧ (sees x (t-7) 0x12 ∨ sees x (t-7) 0x45)
def first (x : Row) (t : Nat) := mark x t ∧ ∀ s<t,¬mark x s

variable {x : Row} {k t r n z : Nat}

def data (p : Nat) := join 1 32 0xa5a8e9cd p
def value (w t : Nat) := (evolve w t).testBit (33-t)

theorem sense (h : Has x (-11) n z) (l : 34+t≤n) (m : t≤33) :
    run x t 22=value z t := by
  have w := h.after (m:=34-t) t (by omega)
  rw [value,w _ (by omega),show (-11:Int)+↑t+↑(33-t:Nat)=22 by omega]

theorem input (h : Primed x) : Has x (-11) 39 (data (operand x)) :=
  (start h).append (m:=7) (fun _ hi => Port.bit x hi)

private theorem table : ∀ p : Fin 128, choose p.val=0 →
    let u := data p.val
    let v := value u
    ((v 0=true → v 1=false → v 2=false → v 3=true) ∧
     (v 0=false → v 1=false → v 2=true → v 3=true)) ∧
    agree 30 (evolve u 4) 0x27d86571=true := by decide +kernel

private theorem pulse {y : Row} (h : Has y (-7) 30 0x27d86571) :
    y 22=true ∧ run y 1 22=true ∧ run y 2 22=false ∧
    (run y 3 22=true → run y 5 22=true) := by
  let u := Fresh.window y 23 5
  have more : Has y (-7+↑(30:Nat)) 5 u := fun _ hi => Fresh.window_bit y 23 hi
  have q := h.append more
  have v (d : Nat) (l : d≤5) : run y d 22=
      (evolve (join 1 30 0x27d86571 u) d).testBit (29-d) := by
    rw [(q.after (m:=30-d) d (by omega)) _ (by omega),
       show (-7:Int)+↑d+↑(29-d:Nat)=22 by omega]
  have m : ∀ j : Fin 32,
      let f := fun d => (evolve (join 1 30 0x27d86571 j.val) d).testBit (29-d)
      f 0=true ∧ f 1=true ∧ f 2=false ∧ (f 3=true → f 5=true) := by decide +kernel
  rw [show y 22=run y 0 22 by rfl,v 0 (by decide),v 1 (by decide),v 2 (by decide),
    v 3 (by decide),v 5 (by decide)]
  exact m ⟨_,Fresh.window_lt y 23 5⟩

def Miss (x : Row) (k : Nat) :=
  let v := fun t => run x (11*k+t) 22
  ((v 0=true → v 1=false → v 2=false → v 3=true) ∧
   (v 0=false → v 1=false → v 2=true → v 3=true)) ∧
  v 4=true ∧ v 5=true ∧ v 6=false ∧ (v 7=true → v 9=true)

theorem miss (h : Primed x) (e : eligible x k) (l : r<k) : Miss x r := by
  have p := h.visit (k:=r) (fun i w => e i (by omega))
  have d : choose (operand (run x (11*r)))=0 := by
    have g := e r l
    simp only [issued,choice,delay,decide_eq_false_iff_not] at g
    exact Classical.byContradiction g
  have a := input p
  obtain ⟨m,b⟩ := table ⟨_,Nat.mod_lt _ (by decide)⟩ d
  have q := pulse ((a.after (m:=30) 4 (by decide)).replace (by decide) b)
  rw [←run_add,←run_add,←run_add,←run_add,←run_add] at q
  refine ⟨?_,q⟩
  simp only [run_add x (11*r),sense a (t:=0) (by decide) (by decide),
    sense a (t:=1) (by decide) (by decide),sense a (t:=2) (by decide) (by decide),
    sense a (t:=3) (by decide) (by decide)]
  exact m

private theorem lonely (u : sees x t z) (p : z=0x12 ∨ z=0x45) {s : Nat}
    (l : t≤s) (r : s<t+8) (a : run x s 22=true) (b : run x (s+1) 22=true) : False := by
  let j := s-t
  have q : run x s 22=z.testBit j := by
    rw [←u _ (by unfold j;omega),show t+j=s by unfold j;omega]
  rw [a] at q
  have v : ∀ i : Fin 8, true=z.testBit i.val → i.val+1<8 ∧ z.testBit (i.val+1)=false := by
    rcases p with rfl|rfl <;> decide
  obtain ⟨w,y⟩ := v ⟨j,by unfold j;omega⟩ q
  dsimp only at w y
  rw [←u _ w,show t+(j+1)=s+1 by unfold j;omega,b] at y
  contradiction

private theorem excluded (h : Primed x) (e : eligible x k)
    (u : sees x t z) (p : z=0x12 ∨ z=0x45) (l : t+7<11*k+3) : False := by
  let j := t/11
  have a : j<k := by unfold j;omega
  have d : 11*j≤t ∧ t<11*j+11 := by unfold j;omega
  obtain ⟨_,v,w,g,b⟩ := miss h e a
  dsimp only at g b
  by_cases f : t≤11*j+4
  · exact lonely u p f (by omega) v w
  by_cases i : 11*j+8≤t
  · obtain ⟨_,v,w,_⟩ := miss h e (r:=j+1) (by omega)
    exact lonely u p (by omega) (by omega) v w
  have bit (s : Nat) (lt : t≤s) (le : s<t+8) : run x s 22=z.testBit (s-t) := by
    rw [←u _ (by omega),Nat.add_sub_of_le lt]
  rcases show t=11*j+5 ∨ t=11*j+6 ∨ t=11*j+7 by omega with m|m|m
  · rw [bit _ (by omega) (by omega),show 11*j+6-t=1 by omega] at g
    rw [bit _ (by omega) (by omega),bit _ (by omega) (by omega),
      show 11*j+7-t=2 by omega,show 11*j+9-t=4 by omega] at b
    rcases p with rfl|rfl <;> revert b g <;> decide
  · rw [bit _ (by omega) (by omega),show 11*j+6-t=0 by omega] at g
    rw [bit _ (by omega) (by omega),bit _ (by omega) (by omega),
      show 11*j+7-t=1 by omega,show 11*j+9-t=3 by omega] at b
    rcases p with rfl|rfl <;> revert b g <;> decide
  obtain ⟨⟨q,r⟩,_⟩ := miss h e (r:=j+1) (by omega)
  dsimp only at q r
  have y (n : Nat) (hn : n<4) : run x (11*(j+1)+n) 22=z.testBit (4+n) := by
    rw [bit _ (by omega) (by omega),show 11*(j+1)+n-t=4+n by omega]
  rw [y 0 (by decide),y 1 (by decide),y 2 (by decide),y 3 (by decide)] at q r
  rcases p with rfl|rfl <;> revert q r <;> decide

theorem quiet (h : Primed x) (e : eligible x k) (l : t<11*k+3) : ¬mark x t := by
  rintro ⟨m,q|q⟩
  · exact excluded h e q (Or.inl rfl) (by omega)
  exact excluded h e q (Or.inr rfl) (by omega)

end Rule30.LampStop.Station.Watch
