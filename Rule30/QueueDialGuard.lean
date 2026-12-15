import Rule30.QueueDial

/-!
The readout only compares five contiguous ordinary bits at physical
site zero. It needs no calibration state. The live branch is ruled
out including the start-up prefix and windows spanning the join.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial
open Tower.Sentry.Canal
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)

def column (x : Row) (t : Nat) := run x t 0

def window (f : Nat → Bool) (t : Nat) :=
  f t && f (t+1) && !(f (t+2)) && f (t+3) && f (t+4)

def alarm (x : Row) (t : Nat) := ∃ s, t=s+4 ∧ window (column x) s=true
def first (x : Row) (t : Nat) := alarm x t ∧ ∀ u<t, ¬alarm x u

private def transient (more : Bool) (t : Nat) :=
  (Ray.walk (rays more) t).testBit (17-t)

theorem sample (prep more : Bool) {t : Nat} (l : t≤17) :
    column (start prep more) t=transient more t := by
  have q := (east prep more).run t (17-t)
  rw [frame,show (-17:Int)+↑(17-t:Nat)+↑t=0 by omega] at q
  exact q

theorem equalBefore (a b : Bool) {t : Nat} (l : t<17) :
    column (start a false) t=column (start b true) t := by
  rw [sample _ _ (by omega),sample _ _ (by omega)]
  have e : ∀ i : Fin 17,transient false i.val=transient true i.val := by decide +kernel
  exact e ⟨t,l⟩

private theorem liftWindow (f g : Nat → Bool) (s : Nat)
    (q : ∀i, s≤i → i≤s+4 → f i=g i) : window f s=window g s := by
  unfold window
  rw [q s (by omega) (by omega),q (s+1) (by omega) (by omega),
    q (s+2) (by omega) (by omega),q (s+3) (by omega) (by omega),
    q (s+4) (by omega) (by omega)]

theorem fire (prep : Bool) : first (start prep false) 17 := by
  have q (s : Nat) (l : s≤13) :
      window (column (start prep false)) s = window (transient false) s :=
    liftWindow _ _ _ fun _ _ h => sample _ _ (by omega)
  constructor
  · exact ⟨13,rfl,(q 13 (by decide)).trans (by decide +kernel)⟩
  rintro u l ⟨s,rfl,g⟩
  have e : ∀ i : Fin 13,window (transient false) i.val=false := by decide +kernel
  rw [q s (by omega),show window (transient false) s=false from e ⟨s,by omega⟩] at g
  contradiction

theorem quietWall (t : Nat) : Lower (run (lay 0 5 24) t) 0 (5+t) := by
  have d : Off (lay 0 5 24) 0 := Tower.Sentry.Canal.silent (k:=8) (by decide +kernel) _
  induction t with
  | zero => exact lower _ _ _
  | succ t ih => exact ih.next (by simpa using d 0 t)

theorem beatFrom (prep : Bool) {t : Nat} (l : 17≤t) :
    column (start prep true) t=Tower.Sentry.Canal.clock (t+1) := by
  obtain ⟨i,rfl⟩ : ∃ i:Nat,t=17+i := ⟨t-17,by omega⟩
  rw [column,run_add,dock,(quietWall i).current]
  unfold Tower.Sentry.Canal.clock
  rw [show (5+i)%13=(17+i+1)%13 by omega]

private def traceBit (t : Nat) :=
  if t<17 then transient true t else Tower.Sentry.Canal.clock (t+1)

private theorem quietTrace (prep : Bool) (t : Nat) :
    column (start prep true) t=traceBit t := by
  rw [traceBit]
  split
  · exact sample _ _ (by omega)
  exact beatFrom _ (by omega)

private theorem noWord (s : Nat) : window traceBit s=false := by
  have q : ∀ i : Fin 30, window traceBit i.val=false := by decide +kernel
  by_cases l : s<30
  · exact q ⟨s,l⟩
  let j := 17+(s-17)%13
  have e (i : Nat) : traceBit (s+i)=traceBit (j+i) := by
    unfold traceBit Tower.Sentry.Canal.clock j
    rw [if_neg (by omega),if_neg (by omega),show (s+i+1)%13=(17+(s-17)%13+i+1)%13 by omega]
  have h : window traceBit s=window traceBit j := by
    unfold window
    rw [show traceBit s=traceBit j from e 0,e 1,e 2,e 3,e 4]
  rw [h]
  exact q ⟨j,by unfold j;omega⟩

theorem never (prep : Bool) (t : Nat) : ¬alarm (start prep true) t := by
  rintro ⟨s,_,h⟩
  rw [funext (quietTrace prep),noWord] at h
  contradiction

/-- At the marked contact, no predicate of the last four samples
alone can distinguish the live branch at tick 19. -/
theorem fourAlias (prep : Bool) (j : Nat) (l : j≤3) :
    column (start prep false) (17-j)=column (start prep true) (19-j) := by
  rw [sample _ _ (by omega),quietTrace]
  have g : ∀ i : Fin 4, transient false (17-i.val)=traceBit (19-i.val) := by decide +kernel
  exact g ⟨j,by omega⟩

/-- Diagnostic change at one cell. No intervention is made by the detector. -/
def cleared (x : Row) (i : Int) := if i=0 then false else x i

theorem clearedRow : cleared (run (start true false) 17) = run (start true true) 17 := by
  funext i
  by_cases h : i=0
  · subst i
    rw [cleared,if_pos rfl,dock]
    rfl
  simp [cleared,veto,h]

theorem clearedTrace (t : Nat) :
    (if t<17 then column (start true false) t
      else column (cleared (run (start true false) 17)) (t-17)) =
    column (start true true) t := by
  split
  · exact equalBefore _ _ (by omega)
  rw [clearedRow,column,column,←run_add,show 17+(t-17)=t by omega]

theorem vetoQuiet (s : Nat) :
    window (fun t => if t<17 then column (start true false) t
      else column (cleared (run (start true false) 17)) (t-17)) s=false := by
  rw [funext clearedTrace,funext (quietTrace true),noWord]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial
