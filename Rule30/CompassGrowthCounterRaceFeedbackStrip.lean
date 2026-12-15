import Rule30.CompassGrowthCounterRaceFeedbackFeed

/-!
The lower probe stays dark by itself. For the last 18 steps
of its approach, bit k is at 19-d-k with d steps remaining.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Queue.Flare (bit lit Base)
open Stop (detector)

def strip (b : Bool) : Nat → Nat
  | 0 => if b then 0x2f82150b else 0x2f82151b
  | 1 => if b then 0x627deaf6 else 0x627deb06
  | 2 => if b then 0x1e129591 else 0x1e129501
  | 3 => if b then 0x69ed6c6f else 0x69ed6aff
  | 4 => if b then 0x17231419 else 0x17231549
  | 5 => if b then 0x6ce0ec06 else 0x6ce0eab6
  | 6 => if b then 0x239f9401 else 0x239f9551
  | 7 => if b then 0x5e726bfe else 0x5e726aae
  | 8 => if b then 0x29ce1649 else 0x29ce1559
  | 9 => if b then 0x5739f1b8 else 0x5739eaa8
  | 10 => if b then 0x2ce69067 else 0x2ce69557
  | 11 => if b then 0x5421701a else 0x54216aaa
  | 12 => if b then 0x2bdf1005 else 0x2bdf1555
  | 13 => if b then 0x5644effb else 0x5644eaab
  | 14 => if b then 0x31bb9925 else 0x31bb9555
  | 15 => if b then 0xe8886da else 0x50666aaa
  | 16 => if b then 0x79778146 else 0x301a1556
  | 17 => if b then 0x26ca7ec1 else 0x5005eab1
  | _ => if b then 0x5a36123e else 0x2ffa958e

def cell (b : Bool) (d k : Nat) := (strip b d).testBit k

private theorem stepStrip (b : Bool) (d : Fin 18) (k : Fin 31) (l : 3≤k.val) :
    localRule (cell b (d.val+1) k.val) (cell b (d.val+1) (k.val-1)) (cell b (d.val+1) (k.val-2))=
      cell b d.val k.val := by cases b <;> decide +revert +kernel

private theorem topStrip (b : Bool) (d : Fin 19) (k : Fin 3) :
    bit (265-40*↑d.val-↑k.val)=cell b d.val k.val := by cases b <;> decide +revert +kernel

theorem trace (p y : Nat) {t d : Nat} (l : d≤18) (a : t+d=finish p y)
    (k : Nat) (u : k<31) :
    run (feed p y) t (19-↑d-↑k)=cell (send (phase y)) d k := by
  induction d generalizing t k with
  | zero =>
    rw [show t=finish p y by omega,complete]
    exact (by decide +kernel : ∀ b : Bool,∀ p : Fin 31,
      target b (19-↑(0:Nat)-↑p.val)=cell b 0 p.val) _ ⟨k,u⟩
  | succ d ih =>
    induction k using Nat.strongRecOn with
    | ind k prev =>
      by_cases b : k<3
      · rw [behind _ _ (by unfold ray;unfold finish at a;omega),periodic,
          Queue.Flare.same (j:=265-40*↑(d+1:Nat)-↑k) (by unfold finish visit base at a;omega)]
        exact topStrip _ ⟨d+1,by omega⟩ ⟨k,b⟩
      have f := ih (t:=t+1) (by omega) (by omega) k u
      have g := stepStrip (send (phase y)) ⟨d,by omega⟩ ⟨k,u⟩ (by dsimp;omega)
      rw [run,step,show (19:Int)-↑d-↑k-1=19-↑(d+1:Nat)-↑k by omega,
        show (19:Int)-↑d-↑k+1=19-↑(d+1:Nat)-↑(k-2:Nat) by omega,
        show (19:Int)-↑d-↑k=19-↑(d+1:Nat)-↑(k-1:Nat) by omega,
        prev (k-1) (by omega) (by omega),prev (k-2) (by omega) (by omega)] at f
      exact (show ∀ p q r s v : Bool, localRule p r s=v → localRule q r s=v → p=q
        by decide) _ _ _ _ _ f g

theorem dark (p y : Nat) {t d : Nat} (l : d≤18) (a : t+d=finish p y) :
    ¬lit (run (feed p y) t) := by
  have atSite (j : Int) (m : -2≤j) (u : j≤1) :
      run (feed p y) t j=cell (send (phase y)) d (19-↑d-j).toNat := by
    have f := trace p y l a (19-↑d-j).toNat (by omega)
    rwa [show 19-↑d-↑(19-↑d-j).toNat=j by omega] at f
  rw [lit,atSite _ (by decide) (by decide),atSite _ (by decide) (by decide),
    atSite _ (by decide) (by decide),atSite _ (by decide) (by decide)]
  exact (by decide +kernel : ∀ b : Bool,∀ i : Fin 19,
    ¬(cell b i.val (19-↑i.val-(-2):Int).toNat=false ∧
      cell b i.val (19-↑i.val-(-1):Int).toNat=false ∧
      cell b i.val (19-↑i.val-0:Int).toNat=true ∧
      cell b i.val (19-↑i.val-1:Int).toNat=true)) _ ⟨d,by omega⟩



theorem darkBefore (p y : Nat) {t : Nat} (a : t≤finish p y) : ¬lit (run (feed p y) t) := by
  by_cases q : t+19≤finish p y
  · have h : Base (run ether t) 6 (18+39*↑t) := by
      intro j _
      rw [periodic]
      congr 1
      omega
    unfold finish at q
    intro f
    rw [lit,behind _ _ (by unfold ray;omega),behind _ _ (by unfold ray;omega),
      behind _ _ (by unfold ray;omega),behind _ _ (by unfold ray;omega)] at f
    exact h.quiet (by decide) (by omega) f
  exact dark p y (d:=finish p y-t) (by omega) (by omega)

theorem heldAfter {z : Row} {s : Nat} (h : Held z s) (l : s<11) (t : Nat) :
    Held (run z t) ((s+t)%11) := by
  induction t with
  | zero => rw [Nat.add_zero,Nat.mod_eq_of_lt l];exact h
  | succ t ih =>
    rw [run,show (s+(t+1))%11=((s+t)%11+1)%11 by omega]
    exact Held.tick ih (by omega)

theorem alone (p y : Nat) : ¬detector.eventually (feed p y) := by
  rintro ⟨t,f⟩
  rw [Stop.fires] at f
  by_cases h : t≤finish p y
  · exact darkBefore p y h f
  rw [show t=finish p y+(t-finish p y) by omega,run_add,complete] at f
  have e : Held (target (send (phase y))) 6 := by
    refine ⟨wall_base _,?_⟩
    exact (by decide +kernel : ∀ b : Bool,(limit 6).testBit (Center.Reverse.word (target b) 6 9)=true) _
  exact (heldAfter e (by decide) _).1.quiet (by decide) (by unfold color;omega) f

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
