import Rule30.CompassGrowthCounterRaceCancelLaunch

/-!
The nine rows immediately before contact. At distance d the
rightmost possible change is at site 6-d. Low bit k indexes
physical site 9-d-k.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
open Queue.Flare (bit lit)
open Stop (detector)

def strip : Nat → Nat
  | 0 => 0xad8
  | 1 => 0x547
  | 2 => 0xaba
  | 3 => 0x566
  | 4 => 0xaa1
  | 5 => 0x55f
  | 6 => 0xac4
  | 7 => 0x63b
  | _ => 0xa08

def cell (d k : Nat) := (strip d).testBit k

private theorem stepStrip (d : Fin 8) (k : Fin 12) (l : 3≤k.val) :
    localRule (cell (d.val+1) k.val) (cell (d.val+1) (k.val-1)) (cell (d.val+1) (k.val-2))=
      cell d.val k.val := by decide +revert +kernel

private theorem topStrip (d : Fin 9) (k : Fin 3) :
    bit (138-40*↑d.val-↑k.val)=cell d.val k.val := by decide +revert +kernel

theorem trace (x : Nat) {t d : Nat} (l : d≤8) (a : t+d=meet x)
    (k : Nat) (u : k<12) :
    run (lower x) t (9-↑d-↑k)=cell d k := by
  induction d generalizing t k with
  | zero =>
    rw [show t=meet x by omega,(under x).1]
    exact (by decide +kernel : ∀ p : Fin 12,
      target (9-↑(0:Nat)-↑p.val)=cell 0 p.val) ⟨k,u⟩
  | succ d ih =>
    induction k using Nat.strongRecOn with
    | ind k prev =>
      by_cases b : k<3
      · rw [(under x).2 _ (by omega) _ (by unfold right;omega),periodic,
          Queue.Flare.same (j:=138-40*↑(d+1:Nat)-↑k) (by unfold meet base at a;omega)]
        exact topStrip ⟨d+1,by omega⟩ ⟨k,b⟩
      have f := ih (t:=t+1) (by omega) (by omega) k u
      have g := stepStrip ⟨d,by omega⟩ ⟨k,u⟩ (by dsimp;omega)
      rw [run,step,show (9:Int)-↑d-↑k-1=9-↑(d+1:Nat)-↑k by omega,
        show (9:Int)-↑d-↑k+1=9-↑(d+1:Nat)-↑(k-2:Nat) by omega,
        show (9:Int)-↑d-↑k=9-↑(d+1:Nat)-↑(k-1:Nat) by omega,
        prev (k-1) (by omega) (by omega),prev (k-2) (by omega) (by omega)] at f
      exact (show ∀ p q r s v : Bool, localRule p r s=v → localRule q r s=v → p=q
        by decide) _ _ _ _ _ f g

theorem dark (x : Nat) {t d : Nat} (l : d≤8) (a : t+d=meet x) :
    ¬lit (run (lower x) t) := by
  have atSite (j : Int) (m : -2≤j) (u : j≤1) :
      run (lower x) t j=cell d (9-↑d-j).toNat := by
    have f := trace x l a (9-↑d-j).toNat (by omega)
    rwa [show 9-↑d-↑(9-↑d-j).toNat=j by omega] at f
  rw [lit,atSite _ (by decide) (by decide),atSite _ (by decide) (by decide),
    atSite _ (by decide) (by decide),atSite _ (by decide) (by decide)]
  exact (by decide +kernel : ∀ i : Fin 9,
    ¬(cell i.val (9-↑i.val-(-2):Int).toNat=false ∧
      cell i.val (9-↑i.val-(-1):Int).toNat=false ∧
      cell i.val (9-↑i.val-0:Int).toNat=true ∧
      cell i.val (9-↑i.val-1:Int).toNat=true)) ⟨d,by omega⟩


variable {x y t : Nat}

theorem early (a : t+9≤meet x) :
    lit (run (seed x y) t) ↔ lit (run (upper (y+1)) t) := by
  rw [lit,lit,ahead _ _ _ (by unfold right;omega),ahead _ _ _ (by unfold right;omega),
    ahead _ _ _ (by unfold right;omega),ahead _ _ _ (by unfold right;omega)]

theorem safe (a : t≤meet x) (b : t≤meet y) : ¬lit (run (seed x y) t) := by
  intro f
  by_cases e : t+9≤meet x
  · exact (arrival (y+1)).2 t (by unfold meet base at b;unfold due;omega) ((early e).mp f)
  rw [lit,beneath a b (by decide),beneath a b (by decide),
    beneath a b (by decide),beneath a b (by decide)] at f
  exact dark x (t:=t) (d:=meet x-t) (by omega) (by omega) f

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
