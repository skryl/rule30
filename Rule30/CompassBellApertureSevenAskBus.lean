import Rule30.CompassBellApertureSevenAskStage

/-!
Arbitrary finite streams of the two commands. The final rail
continues issuing hidden complements indefinitely, whatever
the last generated state and its eastern continuation.
-/
namespace Rule30.Watched.Control.Seven.Edge.Ask

def head (xs : List Bool) := xs.head?.getD false

def bus (xs : List Bool) := load (xs.flatMap word) (Harbor.rail 0)

def drive : List Bool → Nat → Bool
  | [],i => Harbor.clock i
  | a::xs,i => if i<size a then pulse a i else drive xs (i-size a)

def request (b : Bool) : List Bool → Nat → Prop
  | [],_ => False
  | a::xs,i => if i<size a then a=true ∧ b=true ∧ i=9
    else request (transition a b) xs (i-size a)

theorem fresh (xs : List Bool) : bus xs=load (word (head xs)) (bus xs.tail) := by
  cases xs
  · exact steady.symm
  rw [bus,List.flatMap_cons,joined];rfl

theorem zero (xs : List Bool) : bus xs 0=false := by
  rw [fresh]
  cases head xs <;> rfl

theorem top (xs : List Bool) (i : Nat) (h : i<size (head xs)) :
    drive xs i=pulse (head xs) i := by
  cases xs with
  | nil =>
    have v : ∀ j : Fin 15,Harbor.clock j.val=pulse false j.val := by decide +kernel
    exact v ⟨i,h⟩
  | cons a xs => change i<size a at h;rw [drive,if_pos h];rfl

theorem after (xs : List Bool) (i : Nat) (h : size (head xs)≤i) :
    drive xs i=drive xs.tail (i-size (head xs)) := by
  cases xs with
  | nil =>
    change 15≤i at h
    change Harbor.clock i=Harbor.clock (i-15)
    rw [Harbor.clock,Harbor.clock,show i%15=(i-15)%15 by omega]
  | cons a xs => change size a≤i at h;rw [drive,if_neg (Nat.not_lt.mpr h)];rfl

theorem first (xs : List Bool) (i : Nat) (b : Bool) (h : i<size (head xs)) :
    request b xs i ↔ head xs=true ∧ b=true ∧ i=9 := by
  cases xs with
  | nil => simp [request,head]
  | cons a xs => change i<size a at h;rw [request,if_pos h];rfl

theorem later (xs : List Bool) (i : Nat) (b : Bool) (h : size (head xs)≤i) :
    request b xs i ↔ request (transition (head xs) b) xs.tail (i-size (head xs)) := by
  cases xs with
  | nil => simp [request]
  | cons a xs => change size a≤i at h;rw [request,if_neg (Nat.not_lt.mpr h)];rfl

theorem all (xs : List Bool) {x : Nat} {b : Bool} (h : accept b x) (i : Nat) :
    Good (build (bus xs) x) i (drive xs i) (request b xs i) := by
  induction i using Nat.strongRecOn generalizing xs b x with
  | ind i ih =>
    obtain ⟨⟨y,f,r⟩,g⟩ := stage (head xs) (bus xs.tail) (zero _) h
    rw [fresh xs]
    by_cases u : i<size (head xs)
    · rw [top xs i u,propext (first xs i b u)]
      exact g _ u
    have l := Nat.le_of_not_lt u
    have p (a : Bool) : 0<size a ∧ (i-size a)%15=i%15 ∨ i<size a := by
      cases a <;> simp only [size] <;> split <;> omega
    obtain ⟨z,k⟩ := (p (head xs)).resolve_right u
    have a := ih (i-size (head xs)) (by omega) xs.tail f
    rw [Good,k] at a
    have e : run (build (load (word (head xs)) (bus xs.tail)) x) i=
        run (build (bus xs.tail) y) (i-size (head xs)) := by
      rw [←r,←run_add,Nat.add_sub_of_le l]
    rw [Good,e,after xs i l,later xs i b l]
    exact a

def seed (b : Bool) := if b then 32 else 33

theorem started (b : Bool) : accept b (high 4 (seed b)) := by
  cases b <;> unfold accept <;> decide +kernel

def initial (b : Bool) (xs : List Bool) := build (Harbor.coast 4 (bus xs)) (seed b)

theorem entered (b : Bool) (xs : List Bool) :
    run (initial b xs) 4=build (bus xs) (high 4 (seed b)) :=
  Harbor.roll 4 _ _ _ (by decide)

def clock (xs : List Bool) (t : Nat) := if t<4 then true else drive xs (t-4)

theorem physical (b : Bool) (xs : List Bool) (t : Nat) :
    let s := initial b xs
    run s t 0=clock xs t ∧
      (detector.fires (run s t) ↔ t%15=13 ∧ run s t 3=true) ∧
      (detector.fires (run s t) ↔ 4≤t ∧ request b xs (t-4)) := by
  dsimp only
  by_cases l : t<4
  · have p : run (initial b xs) t 0=true := by
      rw [initial,Harbor.roll _ _ _ _ (by omega),Control.center]
      obtain ⟨k,h⟩ : ∃ k,4-t=k+1 := ⟨4-t-1,by omega⟩
      rw [h];rfl
    have q : ¬detector.fires (run (initial b xs) t) := by
      intro u
      have v := (wordTest _).mp u |>.1.1 (4-t) (by omega)
      rw [←run_add,Nat.add_sub_of_le (by omega),entered,Control.center,zero] at v
      contradiction
    exact ⟨by rw [clock,if_pos l,p],iff_of_false q (by omega),iff_of_false q (by omega)⟩
  have u := Nat.le_of_not_lt l
  have g := all xs (started b) (t-4)
  rw [Good,←entered,←run_add,Nat.add_sub_of_le u,show (t-4)%15=9 ↔ t%15=13 by omega] at g
  rw [clock,if_neg l,and_iff_right u]
  exact g

end Rule30.Watched.Control.Seven.Edge.Ask
