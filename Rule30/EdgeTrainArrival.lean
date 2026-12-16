import Rule30.EdgeTrainSend

/-! Three positive one-cell reads, one every three ticks. The
addresses alternate 0, -1, 0. A second fixed three-cell test gives
the same readings four ticks later. -/
namespace Rule30.EdgeTrain
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
variable {x y : Row} {a i : Int} {z v n t k : Nat} {b : Bool}
variable {m : Movie} {w : Triple}

def site (k : Nat) : Int := if k=1 then -1 else 0

def arrival (n k : Nat) := delay n+3*k

def accept (l c r : Bool) :=
  (0x9e:Nat).testBit (l.toNat+2*c.toNat+4*r.toNat)

def station (x : Row) := accept (x (-5)) (x (-4)) (x (-3))

def Arrive (m : Movie) (n : Nat) (w : Triple) :=
  ∀k,k<3 → m (arrival n k) (site k)=w.get k ∧
    station (m (arrival n k+4))=w.get k

def Transport (m : Movie) (n : Nat) :=
  ∀k,k<3 → m (arrival n k) (site k)=m k (emitter n k) ∧
    station (m (arrival n k+4))=m k (emitter n k)

def packet (w : Triple) (u : Nat) := steps (merged w) (2+u)

theorem sample (w : Triple) :
    (packet w 0).testBit 23=w.first ∧
    (packet w 3).testBit 25=w.second ∧
    (packet w 6).testBit 29=w.third ∧
    accept ((packet w 4).testBit 22) ((packet w 4).testBit 23)
      ((packet w 4).testBit 24)=w.first ∧
    accept ((packet w 7).testBit 25) ((packet w 7).testBit 26)
      ((packet w 7).testBit 27)=w.second ∧
    accept ((packet w 10).testBit 28) ((packet w 10).testBit 29)
      ((packet w 10).testBit 30)=w.third := by
  obtain ⟨a,b,c⟩ := w
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem Settled.arrive (h : Settled m n w) : Arrive m n w := by
  have read (u j : Nat) (i : Int) (l : j<31) (g : i+23+↑u=↑j) :
      m (delay n+u) i=(packet w u).testBit j := by
    have p := h (8*n+(2+u))
    rw [steps_add,returns (check w).2.2.2.2,
      show 37+(8*n+(2+u))=delay n+u by unfold delay;omega] at p
    rw [show i=startAt n-37-↑(8*n+(2+u):Nat)+↑j by unfold startAt;omega]
    exact p.data j l
  intro k l
  obtain ⟨a,b,c,d,e,f⟩ := sample w
  unfold arrival station
  rw [Nat.add_assoc]
  rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl
  · rw [read _ 23 _ (by decide) (by decide),read _ 22 _ (by decide) (by decide),
        read _ 23 _ (by decide) (by decide),read _ 24 _ (by decide) (by decide)]
    exact ⟨a,d⟩
  · rw [read _ 25 _ (by decide) (by decide),read _ 25 _ (by decide) (by decide),
        read _ 26 _ (by decide) (by decide),read _ 27 _ (by decide) (by decide)]
    exact ⟨b,e⟩
  rw [read _ 29 _ (by decide) (by decide),read _ 28 _ (by decide) (by decide),
      read _ 29 _ (by decide) (by decide),read _ 30 _ (by decide) (by decide)]
  exact ⟨c,f⟩

theorem transport (s : Sent m n w) (a : Arrive m n w) : Transport m n := by
  intro k l
  rw [s _ l]
  exact a _ l

theorem autonomous (n : Nat) (w : Triple) (tail : Row) :
    Sent (free n w tail) n w.out ∧ Arrive (free n w tail) n w.out ∧
    Transport (free n w tail) n := by
  have a := naturalSend n w tail
  have b := (naturalReady n w tail).arrive
  exact ⟨a,b,transport a b⟩

theorem arbitrary (n : Nat) (w : Triple) (tail : Row) :
    Sent (free n w.out tail) n w ∧ Arrive (free n w.out tail) n w := by
  obtain ⟨a,b,_⟩ := autonomous n w.out tail
  rw [Triple.inverse] at a b
  exact ⟨a,b⟩

theorem controlled (n : Nat) (w : Triple) (tail : Row) :
    Sent (assign n w tail) n w ∧ Arrive (assign n w tail) n w ∧
    Transport (assign n w tail) n := by
  have a := assignedSend n w tail
  have b := (assignedReady n w tail).arrive
  exact ⟨a,b,transport a b⟩

end Rule30.EdgeTrain
