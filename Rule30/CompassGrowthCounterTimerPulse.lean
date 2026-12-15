import Rule30.CompassGrowthCounterTimerDelay

/-!
A raw one-cell stationary detector at the physical origin. The bit
governing one later handoff also propagates left through a clear
interval. It reaches the detector at the prescribed ordinary time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Timer

def detector : Detector := ⟨0,[true],by decide⟩

theorem fires (x : Row) : detector.fires x ↔ x 0=true := by
  constructor
  · intro h
    exact h ⟨0,by decide⟩
  intro h i
  have l : i.val<1 := i.isLt
  simp [detector,show i.val=0 by omega,h]

theorem cone {x : Row} {t : Nat} (h : ∀ i, -(t:Int)≤i → i<(t:Int) → x i=false)
    (a : Nat) (l : a≤t) :
    run x a (↑t-(a:Int))=x t ∧
      ∀ i, -(t:Int)+↑a≤i → i<↑t-(a:Int) → run x a i=false := by
  induction a with
  | zero =>
    simp only [run,Int.natCast_zero,Int.sub_zero,Int.add_zero]
    exact ⟨trivial,h⟩
  | succ a ih =>
    obtain ⟨b,g⟩ := ih (by omega)
    constructor
    · rw [run,step,g _ (by omega) (by omega),g _ (by omega) (by omega),
        show (t:Int)-↑(a+1:Nat)+1=↑t-(a:Int) by omega,b]
      simp [localRule]
    intro i u v
    rw [run,step,g _ (by omega) (by omega),g _ (by omega) (by omega),
      g _ (by omega) (by omega)]
    rfl

variable {k : Nat} (p : Program k) (c : State k) (n t : Nat)

def origin := ((t:Int)-site p c n t).toNat
def physical (b : Bool) := Stored.Clock.shift (row p c n t b).data (origin p c n t)

theorem location : (↑(origin p c n t):Int)=↑t-site p c n t := by
  have := (room p c n t).2
  unfold origin
  omega

theorem raw (b : Bool) :
    physical p c n t b t=b ∧
      ∀ i, -(t:Int)≤i → i<(t:Int) → physical p c n t b i=false := by
  obtain ⟨_,_,a,_,d⟩ := shape p c n t b
  have l := (room p c n t).1
  have y := location p c n t
  constructor
  · rw [physical,Stored.Clock.shift,show (t:Int)-↑(origin p c n t)=site p c n t by omega]
    exact a
  intro i f g
  rw [physical,Stored.Clock.shift]
  exact d _ (by omega) (by omega)

theorem pulse (b : Bool) :
    let x := physical p c n t b
    (∀ i<t, ¬detector.fires (run x i)) ∧
      run x t 0=b ∧ (detector.fires (run x t) ↔ b=true) := by
  obtain ⟨d,h⟩ := raw p c n t b
  have a := (cone h t (Nat.le_refl _)).1
  rw [Int.sub_self,d] at a
  refine ⟨?_,a,by rw [fires,a]⟩
  intro i hi
  rw [fires,(cone h i (by omega)).2 _ (by omega) (by omega)]
  decide

theorem one_site (i : Int) :
    physical p c n t false i≠physical p c n t true i ↔ i=↑t := by
  by_cases h : i=↑t
  · rw [h,(raw p c n t false).1,(raw p c n t true).1]
    simp
  have a : i-↑(origin p c n t)≠site p c n t := by
    have := location p c n t
    omega
  simp [physical,Stored.Clock.shift,row,trimmed,a,h]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Timer
