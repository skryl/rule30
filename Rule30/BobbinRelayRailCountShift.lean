import Rule30.BobbinRelayRailCountPhysical

/-!
Twenty-eight fresh sites increase the count without consuming a scan.
A four-site prefix 3 recovers a count after consuming its leading cold
trit. Prefix 2 instead forces a hot marker, independent of every deeper
arrival. This is the choice used to write a resettable counter.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
open RingScan Carry Shadow.Control
set_option Elab.async false

def wave28 : Tape := (0x30f4c3d : Nat).testBit
def afterHot : Tape := (0xf4c3d2 : Nat).testBit
def low : Tape := (2 : Nat).testBit
def high : Tape := (3 : Nat).testBit

def rotate : Trace := [hot,warm,hot,cold,hot,cold,cold]
def closeIn : Trace := [hot,warm,hot,cold,hot,cold,hot]

theorem waveTable : walk pulse wave28 28=pulse ∧
    ∀ i : Fin 28,fillTrace pulse wave28 i.val=wave28 i.val := by decide +kernel

theorem afterTable : walk [hot] wave28 28=[cold] ∧
    ∀ i : Fin 28,fillTrace [hot] afterHot i.val=wave28 i.val := by decide +kernel

theorem highTable : walk rotate high 4=pulse ∧
    ∀ i : Fin 4,fillTrace rotate high i.val=high i.val := by decide +kernel

theorem closeTable : walk closeIn high 4=pulse ∧
    ∀ i : Fin 4,fillTrace closeIn low i.val=high i.val := by decide +kernel

variable {x s : Tape} {n k : Nat}

theorem force (w : Window x n 4 low) : trace x (n+4) 1=[hot] :=
  w.peel slices.2.2.2.2.2.2.2.2 fun _ => rfl

theorem markFromHot (w : Window x n 28 wave28) (h : trace x n 1=[hot]) :
    Holds x (n+28) 0 := by
  obtain ⟨_,_,a,b,c,d,e,f,g⟩ := slices
  have a₀ := (w.sweep h).trans afterTable.1
  have a₁ := w.cycle h afterTable.2
  have a₂ : trace (passes x 1) (n+28) 7=[hot,warm,hot,cold,hot,cold,hot] :=
    a₁.peel a fun h => h.peel b fun h => h.peel c fun h =>
      h.peel d fun h => h.peel e fun h => h.peel f fun h => h.peel g fun _ => rfl
  exact (join x (n+28) 1 7).trans (by rw [a₀,a₂];rfl)

theorem shift (w : Window x n 28 wave28) (h : Holds x n k) :
    Holds x (n+28) (k+1) := by
  induction k generalizing x with
  | zero =>
    rw [Holds,show length 0=7+1 by decide,join,zero] at h
    obtain ⟨a,b⟩ := List.append_inj h (size _ _ 7)
    have t := (w.sweep a).trans waveTable.1
    have r := markFromHot (w.cycle a waveTable.2) b
    exact (join x (n+28) 7 (length 0)).trans (by rw [t,r];rfl)
  | succ k ih =>
    rw [Holds,show length (k+1)=7+length k by unfold length;omega,join,more] at h
    obtain ⟨a,b⟩ := List.append_inj h (size _ _ 7)
    have t := (w.sweep a).trans waveTable.1
    have r := ih (w.cycle a waveTable.2) b
    rw [Holds,more,show length (k+1+1)=7+length (k+1) by unfold length;omega,join,t,r]

theorem append (h : Ready x n k (Rec.concat wave28 28 s)) : Ready x (n+28) (k+1) s := by
  have w : Window x n 28 wave28 := fun i hi => (congrFun h.tail i).trans (if_pos hi)
  exact ⟨shift w h.profile,by rw [Rec.split,h.tail,Rec.tail]⟩

def body (k : Nat) := hot::rest k

theorem recover (w : Window x n 4 high) (h : trace x n (7*k+7)=body k) :
    Holds x (n+4) k := by
  induction k generalizing x with
  | zero =>
    have a : trace x n 7=closeIn := h
    have t := (w.sweep a).trans closeTable.1
    have r := force (w.cycle a closeTable.2)
    exact (join x (n+4) 7 1).trans (by rw [t,r];rfl)
  | succ k ih =>
    rw [show 7*(k+1)+7=7+(7*k+7) by omega,join,
      show body (k+1)=rotate++body k from rfl] at h
    obtain ⟨a,b⟩ := List.append_inj h (size _ _ 7)
    have t := (w.sweep a).trans highTable.1
    have r := ih (w.cycle a highTable.2) b
    rw [Holds,more,show length (k+1)=7+length k by unfold length;omega,join,t,r]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
