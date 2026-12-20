import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStop

/-!
A concrete common pair of exteriors. The active mode subtracts one
on every 272-tick turn. A change at one cell selects a two-turn hold
loop instead. Enabling that loop on its first face gives the ordinary
arithmetic marker. On the other face the same edit starts a silent
counter with three running low bits.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)
open Loop (port)
set_option maxHeartbeats 2500000
set_option maxRecDepth 3700

def east := frame (Loop.dormant false 0) 34
def fit (n : Nat) : Row := fun i =>
  if i<port-22 then false else if i<port then n.testBit (i-(port-22)).toNat else east i
def program (w : Word) := fit w.seed
def asleep (b : Bool) := fit (Mode.hold b false).seed
def enable (x : Row) (j : Int) := put x (j-9) true
def other (b : Bool) : Word := ⟨⟨true,true,true⟩,b⟩

theorem supplied : Supply east port := by
  intro n i l
  obtain ⟨q,z,e⟩ := Loop.driver false 0 (34+n) (34+i) (by omega)
  rw [Ruler.add] at z
  refine ⟨q,z,?_⟩
  change HiddenFollow.Phase.eff q=Table.clock (603+0+(34+i)) at e
  rw [e,free,Switch.drive,if_pos rfl,Table.clock,Table.clock,
    show (603+0+(34+i))%68=(25+i)%68 by omega]

theorem load (s : Mode) : Placed (fit s.seed) port s ∧ Supply (fit s.seed) port := by
  constructor
  · intro i l
    rw [fit,if_neg (by omega),if_pos (by omega),show (port-22+↑i-(port-22)).toNat=i by omega]
  apply supplied.congr
  intro i l
  rw [fit,if_neg (by omega),if_neg (by omega)]

theorem blank (n : Nat) (i : Int) (l : i<port-22) : fit n i=false := by
  rw [fit,if_pos l]

theorem periodic (n : Nat) (i : Int) (l : home 0 1≤i) : fit n (i+12226)=fit n i := by
  have a : port≤i := by unfold home at l;unfold port;omega
  rw [fit,if_neg (by omega),if_neg (by omega),fit,if_neg (by omega),if_neg (by omega),east,
    frame,frame,show i+12226+↑(34:Nat)=i+↑(34:Nat)+12226 by omega]
  let x := Loop.dormant false 0
  have h (t : Nat) (m : Int) :
      run x t (m+12226)=run (fun i=>x (i+12226)) t m := by rw [Stream.shift]
  rw [h]
  apply light_cone
  intro p lo _
  change Loop.dormant false 0 (p+12226)=Loop.dormant false 0 p
  have u : ray≤p := by unfold home at l;unfold ray;omega
  rw [Loop.background _ _ _ (Or.inr (by omega)),Loop.background _ _ _ (Or.inr (by omega)),
    if_neg (by omega),if_neg (by omega),show (p+12226-3159).toNat%12226=(p-3159).toNat%12226 by
      unfold home at l;omega]

theorem alarm (w : Word) (t : Nat) :
    Mark (frame (program w) t) port ↔ t%4352=272*w.value+151 :=
  At.when (load (.run w)).1 (load (.run w)).2 t

theorem sleep (b : Bool) (t : Nat) : ¬Mark (frame (asleep b) t) port :=
  (load (.hold b false)).1.no_alarm (load (.hold b false)).2 t

theorem start (b : Bool) : asleep b (port-9)=false ∧
    enable (asleep b) port=program (Word.initial b) := by
  constructor
  · cases b <;> decide
  funext i
  by_cases h : i<port-22
  · rw [enable,put,if_neg (by omega),asleep,blank _ _ h,program,blank _ _ h]
  by_cases l : port≤i
  · rw [enable,put,if_neg (by omega),asleep,fit,if_neg h,if_neg (by omega),program,fit,
      if_neg h,if_neg (by omega)]
  have z : ∀b,∀v : Fin 22,(Word.initial b).seed.testBit v.val=
      if v.val=13 then true else (Mode.hold b false).seed.testBit v.val := by decide
  rw [enable,put,asleep,program,fit,if_neg h,if_pos (show i<port by omega),fit,if_neg h,if_pos (show i<port by omega),
    z b ⟨(i-(port-22)).toNat,by omega⟩]
  simp only [show (i=port-9) ↔ (i-(port-22)).toNat=13 by omega]

variable {x : Row} {j : Int} {b u : Bool}

theorem Placed.start (h : Placed x j (.hold b u)) :
    x (j-9)=false ∧
    Placed (enable x j) j (if u then Mode.block (other b) else Mode.run (Word.initial b)) := by
  constructor
  · have a := h 13 (by decide)
    rw [show j-22+↑(13:Nat)=j-9 by omega] at a
    exact a.trans (by cases b <;> cases u <;> decide)
  have z : ∀b,∀u : Bool,∀i : Fin 22,
      (if u then Mode.block (other b) else Mode.run (Word.initial b)).seed.testBit i.val=
      if i.val=13 then true else (Mode.hold b u).seed.testBit i.val := by decide
  intro i l
  rw [enable,put,h i l,z b u ⟨i,l⟩]
  simp only [show (j-22+↑i=j-9) ↔ i=13 by omega]

theorem Supply.start (a : Supply x j) : Supply (enable x j) j :=
  a.congr (fun i l=>by rw [enable,put,if_neg (by omega)])

theorem waiting (b : Bool) (m : Nat) :
    Placed (frame (asleep b) (272*(2*m))) port (.hold b false) := by
  have h : (Mode.hold b false).roll (2*m)=.hold b false := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ]
      exact congrArg Mode.next (congrArg Mode.next ih)
  have a := load (.hold b false)
  have z := a.1.loop a.2 (2*m)
  rw [h] at z
  exact z

theorem even (b : Bool) (m t : Nat) :
    let y := frame (asleep b) (272*(2*m))
    y (port-9)=false ∧
    (Mark (frame (enable y port) t) port ↔ t%4352=272*(4+8*b.toNat)+151) := by
  have e := (waiting b m).start
  have a : At (enable (frame (asleep b) (272*(2*m))) port) port (Word.initial b) := e.2
  have g := ((load (.hold b false)).2.tail (2*m)).start
  refine ⟨e.1,?_⟩
  rw [a.when g,show (Word.initial b).value=4+8*b.toNat by cases b<;>decide]

theorem odd (b : Bool) (m t : Nat) :
    let y := frame (asleep b) (272*(2*m+1))
    y (port-9)=false ∧ ¬Mark (frame (enable y port) t) port := by
  have h := waiting b m
  have a := (load (.hold b false)).2
  have v : Placed (frame (asleep b) (272*(2*m+1))) port (.hold b true) := by
    rw [Nat.mul_succ,Ruler.add]
    exact h.loop (a.tail _) 1
  have z : Placed (enable (frame (asleep b) (272*(2*m+1))) port) port (.block (other b)) := v.start.2
  exact ⟨v.start.1,z.blocked (a.tail _).start t⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate
