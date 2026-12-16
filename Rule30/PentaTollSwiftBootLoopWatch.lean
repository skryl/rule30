import Rule30.PentaTollSwiftBootLoopRig

/-! Every-tick alarm for the isolated-site launch, including the
initial 344 ticks and all six turns before the reset. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Loop
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def early (b : Bool) (k : Nat) :=
  if k%2=0 then (Send.cards (k/2)).mode.second.addr (false,b)
  else dest Send.cards (Send.menu none) (k/2) (false,b)

def chart (x : Row) (b : Bool) (k : Nat) :=
  if k<6 then early b k
  else launch (run x 417222) Remote.cards Remote.menu (k-6)

theorem quiet (b : Bool) (k : Nat) (l : k<6) : early b k≠2 := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

variable {b : Bool} {x : Row}

theorem prior (h : Ready x Send.cards (Send.menu none) 0 (false,b))
    (j : Nat) (l : j<3) :
    Ready (run x (length*j)) Send.cards (Send.menu none) j (false,b) := by
  have e := Send.move (c:=b) h (by cases b <;> rfl)
  have d := Send.move (c:=b) e (by cases b <;> rfl)
  rw [←run_add] at d
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · exact h
  · exact e
  exact d

theorem watch (h : Ready x Send.cards (Send.menu none) 0 (false,b)) :
    Eye.Watch x (chart x b) := by
  constructor
  intro k
  rw [chart]
  split
  · rename_i g
    obtain ⟨j,rfl|rfl⟩ := halves k
    · rw [early,if_pos (by omega),show 2*j/2=j by omega,
        depart,show period*(2*j)=length*j by unfold period length;omega,run_add]
      exact ⟨_,(effect (p:=Send.cards) (s:=Send.menu none) (j:=j) (a:=(false,b))
        (prior h j (by omega)).installed).launch⟩
    rw [early,if_neg (by omega),show (2*j+1)/2=j by omega,depart,
      show period*(2*j+1)=length*j+period by unfold period length;omega,run_add,run_add]
    exact ⟨_,(effect (p:=Send.cards) (s:=Send.menu none) (j:=j) (a:=(false,b))
      (prior h j (by omega)).installed).landing⟩
  rename_i g
  have s := (Send.sends h).2.2.2.2.watch.starts (k-6)
  rw [←run_add,show 417222+depart (k-6)=depart k by unfold depart period;omega] at s
  exact s

theorem startup (h : Ready (run x 344) Send.cards (Send.menu none) 0 (false,b))
    {t : Nat} (l : t<417566) (e : sparse (run x) t) : False := by
  by_cases a : t<344
  · let d := 344+anchor 0-t
    have q : t+d=344+anchor 0 := by unfold d anchor;omega
    let j : Fin 31 := ⟨(d-101)/570,by unfold anchor at q;omega⟩
    have r : j.val=(d-101)/570 := rfl
    have u := (highs j).1
    let z := 965+probe j-d
    have o : 325≤z ∧ z≤905 := by unfold z probe;unfold anchor at q;omega
    have p := (watch h).blank 0 o.1 o.2
    rw [←run_add,show 344+(depart 0+z)=t+probe j by unfold anchor at q;unfold depart z;omega,e.2] at p
    exact Bool.false_ne_true p.symm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
  have e' : sparse (run (run x 344)) n := by
    simpa only [sparse,Nat.add_assoc,run_add x 344] using e
  obtain ⟨k,rfl,f⟩ := (watch h).sparseOnly e'
  have g : k<6 := by unfold anchor period at l;omega
  rw [chart,if_pos g] at f
  exact quiet _ _ g f

theorem alarm (b : Bool) (w : List Bool) (t : Nat) :
    let y := row b w
    sparse (run y) t ↔ t=1263245 ∧ first y=false ∧ second y=true := by
  dsimp only
  by_cases l : t<417566
  · exact iff_of_false (startup (captured b w) l) (fun d=>by omega)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  have e := Remote.alarm (sent b w).2.2.2.2 n
  rw [(pickups _).1,(pickups _).2] at e
  simpa only [sparse,Nat.add_assoc,run_add _ 417566,
    show 417566+n=1263245 ↔ n=845679 by omega] using e

end Rule30.Penta.Toll.Swift.Hold.Boot.Loop
