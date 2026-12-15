import Rule30.CompassGrowthCounterRaceDual

/-!
The two possible X outcomes differ at a single site one tick
before the socket opens. Both backward strips avoid 0011.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Queue.Flare (bit lit)

/-- At d ticks to closure, low bit k is physical site 17-d-k. -/
def low : Nat → Nat
  | 0 => 0x4f0c4
  | 1 => 0xb903b
  | 2 => 0x67008
  | 3 => 0x1cff7
  | 4 => 0x424a
  | 5 => 0xfbdb5
  | 6 => 0x2528c
  | 7 => 0xdad83
  | 8 => 0x46280
  | 9 => 0xc1d7f
  | 10 => 0x3f312
  | 11 => 0x90ee
  | 12 => 0xf6f99
  | 13 => 0x91487
  | 14 => 0x6eb7c
  | _ => 0x19513

def cell (b : Bool) (d k : Nat) := (if b then Race.strip d else low d).testBit k

private theorem stepStrip (b : Bool) (d : Fin 15) (k : Fin 20) (l : 4≤k.val) :
    localRule (cell b (d.val+1) k.val) (cell b (d.val+1) (k.val-1))
      (cell b (d.val+1) (k.val-2))=cell b d.val k.val := by
  cases b <;> decide +revert +kernel

private theorem topStrip (b : Bool) (d : Fin 16) (k : Fin 4) :
    bit (29-40*↑d.val-↑k.val)=cell b d.val k.val := by decide +revert +kernel

theorem trace (x : Nat) {t d : Nat} (l : d≤15) (a : t+d=change x)
    (k : Nat) (u : k<20) :
    run (lower x) t (17-↑d-↑k)=cell (out (phase x)) d k := by
  induction d generalizing t k with
  | zero =>
    rw [show t=change x by omega,complete x]
    exact (by decide +kernel : ∀ b,∀ p : Fin 20,
      target b (17-↑(0:Nat)-↑p.val)=cell b 0 p.val) _ ⟨k,u⟩
  | succ d ih =>
    induction k using Nat.strongRecOn with
    | ind k prev =>
      by_cases b : k<4
      · rw [under x (by unfold right;omega),periodic,
          Queue.Flare.same (j:=29-40*↑(d+1:Nat)-↑k) (by unfold change clock at a;omega)]
        exact topStrip _ ⟨d+1,by omega⟩ ⟨k,b⟩
      have f := ih (t:=t+1) (by omega) (by omega) k u
      have g := stepStrip (out (phase x)) ⟨d,by omega⟩ ⟨k,u⟩ (by dsimp;omega)
      rw [run,step,show (17:Int)-↑d-↑k-1=17-↑(d+1:Nat)-↑k by omega,
        show (17:Int)-↑d-↑k+1=17-↑(d+1:Nat)-↑(k-2:Nat) by omega,
        show (17:Int)-↑d-↑k=17-↑(d+1:Nat)-↑(k-1:Nat) by omega,
        prev (k-1) (by omega) (by omega),prev (k-2) (by omega) (by omega)] at f
      exact (show ∀ p q r s v : Bool, localRule p r s=v → localRule q r s=v → p=q
        by decide) _ _ _ _ _ f g

theorem dark (x : Nat) {t d : Nat} (l : d≤15) (a : t+d=change x) :
    ¬lit (run (lower x) t) := by
  have atSite (j : Int) (m : -2≤j) (u : j≤1) :
      run (lower x) t j=cell (out (phase x)) d (17-↑d-j).toNat := by
    have f := trace x l a (17-↑d-j).toNat (by omega)
    rwa [show 17-↑d-↑(17-↑d-j).toNat=j by omega] at f
  rw [lit,atSite _ (by decide) (by decide),atSite _ (by decide) (by decide),
    atSite _ (by decide) (by decide),atSite _ (by decide) (by decide)]
  exact (by decide +kernel : ∀ b,∀ i : Fin 16,
    ¬(cell b i.val (17-↑i.val-(-2):Int).toNat=false ∧
      cell b i.val (17-↑i.val-(-1):Int).toNat=false ∧
      cell b i.val (17-↑i.val-0:Int).toNat=true ∧
      cell b i.val (17-↑i.val-1:Int).toNat=true)) _ ⟨d,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
