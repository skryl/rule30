import Rule30.CompassGrowthCounterRace

/-!
On a successful lower arrival, all but the last fourteen ticks of
silence follow by the rightmost front bound. Check the short interval
around the detector by an explicit backwards strip. The high socket
then protects every later tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Queue.Flare (bit lit)
open Stop (detector fires)

variable {x y : Nat}

theorem beneath (h : x<y) {t : Nat} (a : t≤change x) {i : Int} (b : i≤17) :
    run (seed x y) t i=run (lower x) t i := by
  induction t generalizing i with
  | zero =>
    rw [run,run,seed]
    split
    · rfl
    rename_i l
    have f := (under x).2 0 (Nat.zero_le _) i (by unfold right change;omega)
    rw [run,run] at f
    rw [f,upper,if_pos (by unfold head;omega)]
  | succ t ih =>
    by_cases l : right x+↑(t+1:Nat)<i
    · rw [above _ _ _ l,(under x).2 _ a _ l,before _ _ (by
        unfold head;unfold change at a;omega)]
    have u : i≤11 := by unfold right at l;omega
    rw [run,run,step,step,ih (by omega) (by omega),ih (by omega) (by omega),
      ih (by omega) (by omega)]

theorem armed (h : x<y) : Beacon.Armed (run (seed x y) (change x)) 0 := by
  have a (i : Int) (l : i≤13) : run (seed x y) (change x) i=stopRow i := by
    rw [beneath h (Nat.le_refl _) (by omega),(under x).1]
  refine ⟨Stop.Wave.below high.live (fun i l => a _ (by change i<13 at l;omega)),?_⟩
  rw [a _ (by decide)]
  exact high.held

/-- At d ticks to closure, low bit k is physical site 17-d-k. -/
def strip : Nat → Nat
  | 0 => 0x4f0d4
  | 1 => 0xb902b
  | 2 => 0x66fd8
  | 3 => 0x1a247
  | 4 => 0x5dba
  | 5 => 0xfc465
  | 6 => 0x93c1c
  | 7 => 0x6d3f3
  | 8 => 0xa3090
  | 9 => 0x60f6f
  | 10 => 0x1f4a2
  | 11 => 0x4b5e
  | 12 => 0xfb8a9
  | 13 => 0x26757
  | 14 => 0xe1cac
  | _ => 0x9f363

def cell (d k : Nat) := (strip d).testBit k

private theorem stepStrip (d : Fin 15) (k : Fin 20) (l : 6≤k.val) :
    localRule (cell (d.val+1) k.val) (cell (d.val+1) (k.val-1)) (cell (d.val+1) (k.val-2))=
      cell d.val k.val := by decide +revert +kernel

private theorem topStrip (d : Fin 16) (k : Fin 6) :
    bit (29-40*↑d.val-↑k.val)=cell d.val k.val := by decide +revert +kernel

theorem trace (x : Nat) {t d : Nat} (l : d≤15) (a : t+d=change x)
    (k : Nat) (u : k<20) :
    run (lower x) t (17-↑d-↑k)=cell d k := by
  induction d generalizing t k with
  | zero =>
    rw [show t=change x by omega,(under x).1]
    exact (by decide +kernel : ∀ p : Fin 20,
      stopRow (17-↑(0:Nat)-↑p.val)=cell 0 p.val) ⟨k,u⟩
  | succ d ih =>
    induction k using Nat.strongRecOn with
    | ind k prev =>
      by_cases b : k<6
      · rw [(under x).2 _ (by omega) _ (by unfold right;omega),periodic,
          Queue.Flare.same (j:=29-40*↑(d+1:Nat)-↑k) (by unfold change at a;omega)]
        exact topStrip ⟨d+1,by omega⟩ ⟨k,b⟩
      have f := ih (t:=t+1) (by omega) (by omega) k u
      have g := stepStrip ⟨d,by omega⟩ ⟨k,u⟩ (by dsimp;omega)
      rw [run,step,show (17:Int)-↑d-↑k-1=17-↑(d+1:Nat)-↑k by omega,
        show (17:Int)-↑d-↑k+1=17-↑(d+1:Nat)-↑(k-2:Nat) by omega,
        show (17:Int)-↑d-↑k=17-↑(d+1:Nat)-↑(k-1:Nat) by omega,
        prev (k-1) (by omega) (by omega),prev (k-2) (by omega) (by omega)] at f
      exact (show ∀ p q r s v : Bool, localRule p r s=v → localRule q r s=v → p=q
        by decide) _ _ _ _ _ f g

theorem dark (x : Nat) {t d : Nat} (l : d≤15) (a : t+d=change x) :
    ¬lit (run (lower x) t) := by
  have atSite (j : Int) (m : -2≤j) (u : j≤1) :
      run (lower x) t j=cell d (17-↑d-j).toNat := by
    have f := trace x l a (17-↑d-j).toNat (by omega)
    rwa [show 17-↑d-↑(17-↑d-j).toNat=j by omega] at f
  rw [lit,atSite _ (by decide) (by decide),atSite _ (by decide) (by decide),
    atSite _ (by decide) (by decide),atSite _ (by decide) (by decide)]
  exact (by decide +kernel : ∀ i : Fin 16,
    ¬(cell i.val (17-↑i.val-(-2):Int).toNat=false ∧
      cell i.val (17-↑i.val-(-1):Int).toNat=false ∧
      cell i.val (17-↑i.val-0:Int).toNat=true ∧
      cell i.val (17-↑i.val-1:Int).toNat=true)) ⟨d,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
