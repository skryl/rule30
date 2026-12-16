import Rule30.MovingLinkCourse

/-! A finite supply for two consecutive repairs. The verified
landing image of each step is the input to the following stage. -/
namespace Rule30.MovingLink.Course
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed

def Supply (x : Row) (d : Int) (n z : Nat) :=
  Lower x d 11 ∧ Has x (d+1) n z

def input (b : Bool) :=
  0x5b81c8393ac16c9614be5927af46e5e17e22f16 ^^^ (if b then 2^101 else 0)

def middle (b : Bool) :=
  if b then 0x66d77ecb62b142af7b9b5bb9236f82decde6e22f16
  else 0x66d77ecb62b14067d9ece26df18694decde6e22f16

def finish (b : Bool) :=
  if b then 0xd166b98592f92cd0af16 else 0x14d6782e4631385552d56

variable {x : Row} {d : Int} {n z k m w : Nat}

theorem Supply.replay (h : Supply x d n z) (t : Nat) (j : Int) (e : j+↑t ≤ d+↑n) :
    run x t j = run (lay d 11 z) t j := by
  induction t generalizing j with
  | zero =>
    by_cases b : j≤d
    · obtain ⟨i,rfl⟩ : ∃ i : Nat, j=d-↑i := ⟨(d-j).toNat,by omega⟩
      rw [run,run,h.1,lower]
    obtain ⟨i,rfl⟩ : ∃ i : Nat, j=d+1+↑i := ⟨(j-d-1).toNat,by omega⟩
    rw [run,run,upper,h.2 _ (by omega)]
  | succ t ih =>
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Supply.clean (h : Supply x d n z) (l : k≤n)
    (g : trace (lay d 11 z) d 11 k) : trace x d 11 k := by
  constructor
  · intro t b
    obtain ⟨u,v⟩ := g.1 t b
    constructor
    · intro i
      rw [h.replay _ _ (by omega),u]
    rw [hit,h.replay _ _ (by omega),h.replay _ _ (by omega)]
    exact v
  intro i
  rw [h.replay _ _ (by omega),g.2]

theorem Supply.fires (h : Supply x d n z) (l : k+16≤n)
    (g : inspect sends k 11 z=true) :
    trace x d 11 k ∧ Pulse (run x k) d := by
  obtain ⟨u,v⟩ := signal g d
  refine ⟨h.clean (by omega) u,?_,?_⟩
  · intro i
    rw [h.replay _ _ (by omega),v.1]
  intro i a
  rw [h.replay _ _ (by omega)]
  exact v.2 _ a

theorem Supply.hole (h : Supply x d n z) (i : Nat) (a : i<n) (l : i<41)
    (q : z.testBit i≠ground 10 (40-i)) : ¬Lower x (d+41) 10 := by
  intro r
  apply q
  rw [h.2 i a,show d+1+↑i=d+41-↑(40-i:Nat) by omega,r]

def landing (m w : Nat) (_ y : Nat) :=
  agree (41+m) y (join 1 41 0xb43a3761b3 w)

theorem Supply.cross (h : Supply x d n z) (l : 53+41+m≤n)
    (q : ¬Lower x (d+41) 10) (g : inspect (landing m w) 53 11 z=true) :
    Link x d ∧ Supply (run x 53) (d+41) m w := by
  obtain ⟨a,y,v,u⟩ := inspected g d
  have tr := h.clean (by omega) a
  have r : Has (run x 53) (d+1) (41+m) y := by
    intro i hi
    rw [h.replay _ _ (by omega),u,upper]
  obtain ⟨f,b⟩ := (r.replace (Nat.le_refl _) v).split
  have e : Lower (run x 53) (d+41) 11 := by
    intro i
    by_cases lt : i<41
    · have w : ∀ i : Fin 41,
          (0xb43a3761b3:Nat).testBit (40-i.val)=ground 11 i.val := by
        decide +kernel
      rw [show d+41-↑i=d+1+↑(40-i:Nat) by omega,←f _ (by omega)]
      exact w ⟨i,lt⟩
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=j+41 := ⟨i-41,by omega⟩
    rw [show d+41-↑(j+41:Nat)=d-↑j by omega,(tr.2.phase (u:=12) (by decide)),
      ground,ground,skew]
  refine ⟨⟨q,tr,e⟩,e,?_⟩
  rw [show d+41+1=d+1+↑(41:Nat) by omega]
  exact b

end Rule30.MovingLink.Course
