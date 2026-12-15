import Rule30.CompassQueueFlareClock
import Rule30.CompassBellGate

/-!
Feed the moving NOR at Bell ray nine into a stationary Flare receiver.
The last eighteen fixed bits are 0x300e6, low bit first. The NOR pulse
is generated on tick one. Tick two presents its complement at the
Flare terminal, with all cells above the two gate inputs unrestricted.
This construction receives the command installed at tick zero only.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Dispatch
open Queue.Flare (Base bit lit rings first Socket)
open Center.Reverse (word)
open Rule30.Plan (Target)
open Pulse (Word)

/-- Coordinates relative to the terminal, which carries Bell ray nine. -/
def source (x : Row) : Row := fun i =>
  if i< -17 then bit (i-53) else
  if i≤0 then (0x300e6:Nat).testBit (i+17).toNat else x (9+i)

def plant (n : Nat) (x : Row) : Row := fun i => source x (i-Queue.Flare.terminal n)

theorem shift (n : Nat) (x : Row) (t : Nat) (i : Int) :
    run (plant n x) t i=run (source x) t (i-Queue.Flare.terminal n) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1-Queue.Flare.terminal n=i-Queue.Flare.terminal n-1 by omega,show i+1-Queue.Flare.terminal n=i-Queue.Flare.terminal n+1 by omega]

theorem base (n : Nat) (x : Row) : Base (plant n x) (Queue.Flare.terminal n-17) (-70) := by
  intro i h
  rw [plant,source,if_pos (by omega)]
  congr 1
  omega

theorem early {n : Nat} (a : 1≤n) (x : Row) (t : Nat) (h : t<2) :
    ¬lit (run (plant n x) t) := by
  have b : Base (run (plant n x) t) (Queue.Flare.terminal n-17-↑t) (-70+38*↑t) := by
    intro i hi
    rw [(base n x).below _ _ (by omega)]
    congr 1
    omega
  exact b.quiet (by unfold Queue.Flare.terminal Queue.Flare.gate;omega)
    (by unfold Queue.Flare.terminal Queue.Flare.gate;omega)

theorem fixed (x : Row) (i : Int) (h : i≤0) : source x i=source (fun _ => false) i := by
  simp [source,h]

theorem one (x : Row) (i : Int) (h : i≤0) :
    run (source x) 1 i=run (source (fun _ => false)) 1 i := by
  by_cases e : i=0
  · subst i
    change localRule true true (x 10)=localRule true true false
    rfl
  change Rule30.step (source x) i=Rule30.step (source (fun _ => false)) i
  rw [Rule30.step,Rule30.step,fixed x _ (by omega),fixed x _ h,fixed x _ (by omega)]

theorem two (x : Row) (i : Int) (h : i<0) :
    run (source x) 2 i=run (source (fun _ => false)) 2 i := by
  change Rule30.step (run (source x) 1) i=Rule30.step (run (source (fun _ => false)) 1) i
  rw [Rule30.step,Rule30.step,one x _ (by omega),one x _ (by omega),one x _ (by omega)]

theorem socket (n : Nat) (x : Row) : Socket (run (plant n x) 2) n := by
  constructor
  · intro i hi
    by_cases b : i<Queue.Flare.terminal n-19
    · rw [(base n x).below _ _ (by omega)]
      congr 1
      unfold Queue.Flare.terminal
      omega
    have table : ∀ k : Fin 12, run (source (fun _ => false)) 2 (↑k.val-19)=bit (6+↑k.val) := by
      decide +kernel
    have u := table ⟨(i-Queue.Flare.terminal n+19).toNat,by unfold Queue.Flare.terminal at *;omega⟩
    dsimp only at u
    rw [shift,two _ _ (by unfold Queue.Flare.terminal;omega),
      show i-Queue.Flare.terminal n=↑(i-Queue.Flare.terminal n+19).toNat-19 by omega,u]
    congr 1
    unfold Queue.Flare.terminal at *
    omega
  have e (i : Int) (h : i<Queue.Flare.terminal n) :
      run (plant n x) 2 i=run (source (fun _ => false)) 2 (i-Queue.Flare.terminal n) := by
    rw [shift,two _ _ (by omega)]
  have matchWord (k : Nat) (i : Int) (h : i+↑k≤Queue.Flare.terminal n) :
      word (run (plant n x) 2) i k=
        word (run (source (fun _ => false)) 2) (i-Queue.Flare.terminal n) k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [word,word,e i (by omega),ih (i+1) (by omega),
        show i+1-Queue.Flare.terminal n=i-Queue.Flare.terminal n+1 by omega]
  rw [matchWord 7 _ (by unfold Queue.Flare.terminal;omega),
    show Queue.Flare.gate n-Queue.Flare.terminal n= -7 by unfold Queue.Flare.terminal;omega]
  decide +kernel

theorem send (n : Nat) (x : Row) :
    run (plant n x) 2 (Queue.Flare.terminal n)=(!run (plant n x) 1 (Queue.Flare.terminal n+1)) := by
  rw [shift,shift,Int.sub_self,show Queue.Flare.terminal n+1-Queue.Flare.terminal n=1 by omega]
  change localRule true false (run (source x) 1 1)=_
  simp [localRule]

theorem pulse (n : Nat) (x : Row) (a : x 9=true) :
    run (plant n x) 1 (Queue.Flare.terminal n+1)=Bell.gate x := by
  rw [shift,show Queue.Flare.terminal n+1-Queue.Flare.terminal n=1 by omega]
  change localRule true (x 10) (x 11)=localRule (x 9) (x 10) (x 11)
  rw [a]

theorem signal {n : Nat} (a : 1≤n) (x : Row) (h : x 9=true) :
    rings (plant n x) ↔ Bell.gate x=true := by
  have e := (socket n x).exact
  rw [send,pulse n x h,Bool.not_eq_false'] at e
  rw [←e]
  constructor
  · rintro ⟨t,g⟩
    by_cases b : t<2
    · exact False.elim (early a x _ b g)
    exact ⟨t-2,by rw [←run_add,Nat.add_sub_cancel' (by omega)];exact g⟩
  rintro ⟨t,g⟩
  exact ⟨2+t,by rw [run_add];exact g⟩

theorem arrival {n : Nat} (a : 1≤n) (x : Row) (h : x 9=true) (b : Bell.gate x=true) :
    first (plant n x) (2+26*(n+1)) := by
  apply first.shift _ (early a x)
  apply (socket n x).sent
  rw [send,pulse n x h,b];rfl

theorem installed {n : Nat} (a : 1≤n) (p : Target) (z j : Nat) (w : Word) :
    rings (plant n (row p z j w)) ↔ phase p j=p.mark ∧ w.head?=some true := by
  obtain ⟨_,_,_,_,_,high,_,_⟩ := display p z j w
  rw [signal a _ high,Bell.pulse]

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Dispatch
