import Rule30.TrackTerminalEvent

/-! Concatenate all replies in observation order. The listener
receives just this bit stream. It does not receive the times or
the partitions into commands, pop tests, and end searches. -/
namespace Rule30.TrackTerminal
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue
set_option Elab.async false

def Stream (v : View) (size d : Nat) (x : Row) : Nat → Word → Prop
  | 0,z => z=[]
  | n+1,z => ∃t u w, Command v size d x t u ∧
      Stream v size d (Ruler.frame x (ticks d x t)) n w ∧ z=u++w

variable {p : CTS.Program} {x : Row} {c : CTS.Config p}

theorem stream (v : View) (s : State c x)
    (h : ∀j,(iterateSource CTS.next c j).tape≠[]) (n : Nat) (z : Word) :
    Stream v p.size (data p).length x n z ↔ z=trace v c n := by
  induction n generalizing c x z with
  | zero => rfl
  | succ n ih =>
    obtain ⟨d,t,_,a,b,f⟩ := command s
    have e : d=false := Bool.eq_false_iff.mpr (fun r => h 0 (b.mp r))
    have l : c.tape≠[] := h 0
    have g := f e
    have u : ∀j,(iterateSource CTS.next (CTS.next c) j).tape≠[] := fun j=>h (j+1)
    rw [Stream,trace]
    constructor
    · rintro ⟨k,y,w,o,m,rfl⟩
      obtain ⟨q,rfl⟩ := (authentic s l).mp o
      obtain ⟨_,rfl⟩ := (a _ _).mp q
      rw [(ih g u _).mp m]
    rintro rfl
    exact ⟨t,_,_,(authentic s l).mpr ⟨(a _ _).mpr ⟨e.symm,rfl⟩,rfl⟩,
      (ih g u _).mpr rfl,rfl⟩

def width : View → Nat
  | .empty => 15
  | .raw => 29

def test : View → Word → Bool
  | .empty,z => z[0]? == some true && z[14]? == some true
  | .raw,z => z[0]? == some true && z[1]? == some true &&
      z[27]? == some true && z[28]? == some true

theorem window (v : View) (z : Word) (i : Nat) :
    test v ((z.drop i).take (width v))=true ↔ Report v z i := by
  cases v <;> simp [width,test,Report,Hit,gap,List.getElem?_take,List.getElem?_drop,
    Nat.add_assoc,and_assoc]

def Visible (v : View) (size d : Nat) (x : Row) (r : Nat) :=
  ∃n z i, Stream v size d x n z ∧ r≤i ∧ test v ((z.drop i).take (width v))=true

theorem readout (v : View) (s : State c x)
    (h : ∀j,(iterateSource CTS.next c j).tape≠[]) (r : Nat) :
    Visible v p.size (data p).length x r ↔ ∃n i, r≤i ∧ Report v (trace v c n) i := by
  constructor
  · rintro ⟨n,z,i,f,l,d⟩
    rw [(stream v s h _ _).mp f,window] at d
    exact ⟨n,i,l,d⟩
  rintro ⟨n,i,l,d⟩
  exact ⟨n,_,i,(stream v s h _ _).mpr rfl,l,(window ..).mpr d⟩

end Rule30.TrackTerminal
