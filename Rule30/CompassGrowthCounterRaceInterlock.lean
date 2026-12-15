import Rule30.CompassGrowthCounterRaceStoreCrop

/-!
A single-site input to an ordinary positive Y visit. Fourteen
ticks before the visit, invert site -9. At the visit the two
pins both read high. The stationary report first appears three
ticks later. Only a small strip of the background is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
open Queue.Flare (lit)

def code : Nat := 0x4e216b7d69
def model (j : Int) := code.testBit (j+19).toNat
def trigger (z : Row) := flip z (-9)
def marked := trigger (run ether 3)

def seen (t : Nat) :=
  let s := Four.sweep 1 code t
  s.testBit (17-t)=false ∧ s.testBit (18-t)=false ∧
    s.testBit (19-t)=true ∧ s.testBit (20-t)=true

private theorem segment (i : Fin 39) :
    code.testBit i.val=trigger ref (↑i.val-19) := by decide +revert +kernel

private theorem table (t : Fin 18) : seen t.val ↔ t.val=17 := by
  unfold seen;decide +revert +kernel

private theorem sample {t : Nat} {j : Int} (l : -19+↑t≤j) (u : j+↑t≤19) :
    run marked t j=(Four.sweep 1 code t).testBit ((j+19).toNat-t) := by
  have f : Switch.Strip model (-19) code := by
    intro i
    rw [model,show ((-19:Int)+↑i+19).toNat=i by omega]
  have e : run marked t j=run model t j := by
    apply light_cone
    intro k b d
    have h : run ether 3=ref := by
      funext i
      rw [periodic,ref];rfl
    have q := segment ⟨(k+19).toNat,by omega⟩
    dsimp only at q
    rw [show (↑(k+19).toNat:Int)-19=k by omega] at q
    rw [marked,h,model,q]
  rw [e,←f.after t,Ruler.frame]
  congr 1;omega

theorem tag : run marked 14 3=true := by
  rw [sample (by decide) (by decide)]
  decide +kernel

theorem pins : run marked 14 4=true ∧ run marked 14 5=true := by
  rw [sample (by decide) (by decide),sample (by decide) (by decide)]
  decide +kernel

theorem flash {t : Nat} (l : t≤17) : lit (run marked t) ↔ t=17 := by
  rw [lit,sample (by omega) (by omega),sample (by omega) (by omega),
    sample (by omega) (by omega),sample (by omega) (by omega)]
  exact table ⟨t,by omega⟩

def Clear (z : Row) := ∀ t : Nat,t≤14 → ∀ j : Int,-19+↑t≤j → j≤5 →
  run z t j=run (run ether 3) t j

variable {z : Row}

theorem front (z : Row) (t : Nat) :
    Rightmost (run (trigger z) t) (run z t) (-9+↑t) := by
  apply Rightmost.after
  exact ⟨by simp [trigger,flip,Growth.replace],
    fun i l => by rw [trigger,flip,Growth.replace,if_neg (by omega)]⟩

theorem Clear.trace (a : Clear z) (t : Nat) (u : t≤14) (j : Int)
    (l : -19+↑t≤j) (h : j≤5) : run (trigger z) t j=run marked t j := by
  induction t generalizing j with
  | zero =>
    have q := a 0 u j l h
    rw [run,run] at q
    rw [run,run,marked,trigger,trigger,flip,flip,Growth.replace,Growth.replace]
    split
    · exact congrArg Bool.not (a 0 u (-9) (by decide) (by decide))
    exact q
  | succ t ih =>
    by_cases b : j≤4
    · rw [run,run,step,step,ih (by omega) _ (by omega) (by omega),
        ih (by omega) _ (by omega) (by omega),ih (by omega) _ (by omega) (by omega)]
    have q := a _ u j l h
    have f := front z (t+1)
    have g := front (run ether 3) (t+1)
    by_cases c : j= -9+↑(t+1:Nat)
    · subst j
      exact (by decide : ∀ x y v w : Bool,x≠v → y≠w → v=w → x=y) _ _ _ _ f.1 g.1 q
    exact (f.2 _ (by omega)).trans (q.trans (g.2 _ (by omega)).symm)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
