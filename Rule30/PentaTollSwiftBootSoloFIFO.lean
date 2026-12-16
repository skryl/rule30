import Rule30.PentaTollSwiftBootSoloOrbit
import Rule30.PentaTollSwiftBootFIFOOrder

/-! One dequeue and one enqueue per single turn. The actual
349-tick lamp is the enqueue event. The next head arrives at
a fixed time independently of all earlier values. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

def queue (x : Row) (d : Nat) : Nat → List Bool
  | 0 => segment (seen x) 0 d
  | j+1 => (queue x d j).tail ++ [emit x j]

theorem earlier (d j : Nat) (l : 0<d) :
    69537*j < 69537*j+349 ∧ 69537*j+349 < 69537*(d+j) := by omega

variable {x : Row} {d n : Nat}

theorem Attached.known (h : Attached x d n) (l : 0<d) (j : Nat) (k : j≤n) :
    queue x d j=segment (seen x) j d := by
  cases d with
  | zero => omega
  | succ d =>
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [queue,ih (by omega),segment,List.tail_cons,
        FIFO.merge (seen x) (j+1) d 1,show j+1+d=d+1+j by omega]
      rw [←h j (by omega)]
      rfl

theorem Attached.fifo (h : Attached x d n) (l : 0<d) (j : Nat) (k : j≤n) :
    (queue x d j).head?=some (run x (69537*j) 220) ∧ (queue x d j).length=d := by
  rw [h.known l j k,FIFO.count]
  cases d with
  | zero => omega
  | succ d => exact ⟨rfl,rfl⟩

def Paired (w : List Bool) (c : Bool) (n : Nat) :=
  ∀b,seen (raw b w) 1=c ∧ Attached (raw b w) 2 n
def Scan (w : List Bool) (c : Bool) (n : Nat) :=
  ∀b,∀j,j≤n+1 → seen (trial (n+1) b w) j=if j%2=0 then b else c

variable {w : List Bool} {c : Bool}

theorem Paired.read (h : Paired w c n) (b : Bool) (j : Nat) (l : j≤n+1) :
    seen (raw b w) j=if j%2=0 then b else c := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => exact standard.start b w
    | 1 => exact (h b).1
    | j+2 =>
      have a := (h b).2 j (by omega)
      rw [show 2+j=j+2 by omega,(standard.signals b w j).1] at a
      rw [show (j+2)%2=j%2 by omega]
      exact a.trans (ih j (by omega) (by omega))

theorem Paired.lamp (h : Paired w c n) (b : Bool) (j : Nat) (l : j≤n+1) :
    emit (raw b w) j=if j%2=0 then b else c :=
  (standard.signals b w j).1.trans (h.read b j l)

theorem scan_iff (w : List Bool) (c : Bool) (n : Nat) : Scan w c n ↔ Paired w c n := by
  constructor
  · intro h b
    have t (j : Nat) (l : j≤n+1) :
        seen (raw b w) j=if j%2=0 then b else c := (standard.finite _ _ _ j l).symm.trans (h b j l)
    refine ⟨t 1 (by omega),?_⟩
    intro j l
    rw [(standard.signals b w j).1,t _ (by omega),t j (by omega),show (2+j)%2=j%2 by omega]
  intro h b j l
  exact (standard.finite _ _ _ j l).trans (h.read b j l)

theorem Paired.shared (h : Paired w c n) (j : Nat) (l : j≤n+1) (e : j%2=1)
    (i : Int) (r : i≤220) :
    run (raw false w) (69537*j) i=run (raw true w) (69537*j) i := by
  by_cases a : i<220
  · exact standard.western false true w w j j i a
  rw [show i=220 by omega]
  exact (h.read false j l).trans (by rw [if_neg (by omega)];exact
    (show seen (raw true w) j=c by rw [h.read true j l,if_neg (by omega)]).symm)

theorem Paired.storage (h : Paired w c n) (j : Nat) (l : j≤n) (e : j%2=1) :
    let x := raw false w
    let y := raw true w
    let t := 69537*j
    ∃z : Int,221≤z ∧ z≤69757 ∧ EyeLatch.Trail x y 220 t z ∧
      EyeLatch.Trail (run x t) (run y t) z 69537 220 := by
  have a : seen (raw false w) (j+1)≠seen (raw true w) (j+1) := by
    rw [h.read false _ (by omega),h.read true _ (by omega),if_pos (by omega),if_pos (by omega)]
    decide
  rw [seen,seen,Nat.mul_succ,run_add,run_add] at a
  obtain ⟨z,k,p⟩ := EyeLatch.follows a
  obtain ⟨i,g,r⟩ := EyeLatch.follows k
  obtain rfl := (standard.isolated w i).mp g
  have u : ¬z≤220 := fun v => k (h.shared j (by omega) e z v)
  have := EyeLatch.bounds p
  exact ⟨z,by omega,by omega,r,p⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo
