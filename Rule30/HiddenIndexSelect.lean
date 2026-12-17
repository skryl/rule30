import Rule30.HiddenIndexTape

/-!
An address needs only one high cell. Install the data at phase
15 with a two-site displacement. Two ordinary ticks then yield
the three pin differences at phase 0, with no other changes.
-/
namespace Rule30.HiddenIndex
open HiddenTile HiddenTile.Relay HiddenSpark
open Ruler (frame)

def tape (f : Data) (i : Int) := braid (tag f) 15 (i+2)

def pin (k : Nat) : Int := 390*↑k+137

def ask (f : Data) (k : Nat) := put (tape f) (pin k) true

theorem idleTape (f : Data) (t : Nat) (i : Int) :
    run (tape f) t i=braid (tag f) (15+t) (i+2-↑t) := by
  induction t generalizing i with
  | zero => simp [run,tape]
  | succ t ih =>
    rw [run,step,ih,ih,ih,Nat.add_succ,← idle _ ((15+t)+1),advance,idle,
        show i+2-↑(t+1:Nat)=i-1+2-↑t by omega,
        show i-1+2-↑t+1=i+2-↑t by omega,
        show i-1+2-↑t+2=i+1+2-↑t by omega]

theorem noMark (f : Data) (t : Nat) : ¬hit (run (tape f) t) := by
  intro h
  apply HiddenBeacon.quiet (tag f) (15+t) (2+2-↑t)
  intro i l
  have e := h i l
  rwa [idleTape,show (2:Int)+↑i+2-↑t=2+2-↑t+↑i by omega] at e

theorem empty (f : Data) (k : Nat) : tape f (pin k)=false := by
  rw [tape,pin,braid,lane,show ((390*↑k+137+2:Int)%26).toNat=9 by omega]
  exact (show ∀ b : Bool, (clock b 15).testBit 9=false by decide) _

theorem single (f : Data) (k : Nat) (j : Int) :
    ask f k j ≠ tape f j ↔ j=pin k := by
  by_cases h : j=pin k <;> simp [h,ask,put,empty]

theorem startQuiet (f : Data) (k t : Nat) (l : t<2) : ¬hit (run (ask f k) t) := by
  intro h
  apply noMark f t
  intro i r
  rw [← h i r]
  apply Rule30.light_cone
  intro j u v
  rw [ask,put,if_neg (by unfold pin;omega)]

def cells (b : Bool) : Nat := if b then 0x97 else 0x197

theorem stencil9 (f : Data) (k : Nat) :
    Strip (ask f k) (390*↑k+133) 9 (cells (f k)) := by
  have c : ∀ b : Bool, ∀ i : Fin 9,
      (if i.val=4 then true else (clock b 15).testBit (5+i.val)) =
      (cells b).testBit i.val := by decide +kernel
  intro i l
  rw [ask,put,pin,tape,braid,lane,
    show (390*↑k+133+↑i+2:Int)/26=5+15*↑k by omega,
    show ((390*↑k+133+↑i+2:Int)%26).toNat=5+i by omega,
    show tag f (5+15*↑k)=f k from middle f k 5 (by decide) (by decide)]
  simp only [show (390*↑k+133+↑i:Int)=390*↑k+137 ↔ i=4 by omega]
  exact c _ ⟨i,l⟩

theorem select (f : Data) (k : Nat) : run (ask f k) 2=query f k true := by
  funext i
  by_cases h : 390*↑k+135≤i ∧ i≤390*↑k+139
  · let j := (i-(390*↑k+135)).toNat
    have l : j<5 := by unfold j;omega
    have z := evolve (stencil9 f k) 2 j l
    rw [frame,show 390*↑k+133+↑j+↑(2:Nat)=i by unfold j;omega] at z
    have q : ∀ b : Bool, ∀ u : Fin 5,
        (play (cells b) 2).testBit u.val =
        ((clock b 0).testBit (5+u.val) ^^ pulse false true (135+↑u.val)) := by
      decide +kernel
    rw [z,query,store,braid,lane,show i/26=5+15*↑k by omega,
      show tag f (5+15*↑k)=f k from middle f k 5 (by decide) (by decide),
      show (i%26).toNat=5+j by unfold j;omega,show i-390*↑k=135+↑j by unfold j;omega]
    exact q _ ⟨j,l⟩
  have u : run (ask f k) 2 i=run (tape f) 2 i := by
    apply Rule30.light_cone
    intro j a b
    rw [ask,put,if_neg (by unfold pin;omega)]
  have v : query f k true i=store f i := Classical.byContradiction fun e =>
    absurd ((marks f k i).mp e) (by omega)
  rw [u,idleTape,v,show i+2-↑(2:Nat)=i by omega]
  rfl

end Rule30.HiddenIndex
