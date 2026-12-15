import Rule30.CompassBellApertureSevenTwistTransit

namespace Rule30.Watched.Control.Seven.Edge.Twist
open FeedRail

def Front (s : Row) (r : Nat) (b : Bool) :=
  ∀ m : Nat,∃ x,Onward x ∧ ∀ i : Int,i≤m → s i=row (train r (half b x)) i

def endSite (r : Nat) : Int := 15*r
def offset (r : Nat) : Int := endSite (r+3)+1
def command (g : Command) (r : Nat) (s : Row) : Row := fun i =>
  if offset r≤i ∧ i<offset r+30 then
    s i ^^ wall 0 i ^^ (glyph g).testBit (i-offset r).toNat
  else s i

variable {s : Row} {r x : Nat} {b : Bool}

theorem Front.stable (h : Front s r b) : Stable s := by
  obtain ⟨_,_,a⟩ := h 0
  intro i u
  rw [a i (by omega),row,left _ _ u]

theorem Front.face (h : Front s r b) : s (endSite r+3)=b := by
  obtain ⟨x,k,a⟩ := h (15*r+3)
  rw [a _ (by unfold endSite;omega),shiftTrain,shift,
    show endSite r+3-↑(15*r:Nat)=1+↑(2:Nat) by unfold endSite;omega,row,right]
  exact (phaseGap b k).2

theorem Front.ether (h : Front s r b) (j : Int) (l : j≤endSite r) : s j=wall 0 j := by
  obtain ⟨_,_,a⟩ := h (15*r)
  rw [a j (by unfold endSite at *;omega),shiftTrain,shift,row,left _ _ (by unfold endSite at *;omega),
    wall,wall,show (j-↑(15*r:Nat))%15=j%15 by omega]

theorem applyCommand (g : Command) (r z : Nat) :
    command g r (row (train (r+5) z))=row (train (r+3) (Motion.prepend 30 (glyph g) z)) := by
  funext i
  rw [command,shiftTrain,shiftTrain,shift,shift,row,row]
  split
  · rename_i h
    obtain ⟨j,l,e⟩ : ∃ j : Nat,j<30 ∧ i=offset r+↑j :=
      ⟨(i-offset r).toNat,by omega,by omega⟩
    rw [left _ _ (by unfold offset endSite at *;omega),wall,wall,
      show (i-↑(15*(r+5):Nat))%15=i%15 by omega,
      show i-↑(15*(r+3):Nat)=1+↑j by unfold offset endSite at *;omega,right,
      Motion.bottom _ _ _ j l,show (i-offset r).toNat=j by omega]
    simp
  rename_i h
  by_cases u : i<offset r
  · rw [left _ _ (by unfold offset endSite at *;omega),
      left _ _ (by unfold offset endSite at *;omega),wall,wall,
      show (i-↑(15*(r+5):Nat))%15=(i-↑(15*(r+3):Nat))%15 by omega]
  obtain ⟨j,l⟩ : ∃ j : Nat,i-↑(15*(r+5):Nat)=1+↑j :=
    ⟨(i-↑(15*(r+5):Nat)-1).toNat,by unfold offset endSite at *;omega⟩
  rw [l,show i-↑(15*(r+3):Nat)=1+↑(30+j:Nat) by omega,right,right,
    ←Nat.testBit_shiftRight,Motion.trim]

theorem commandBits (g : Command) (h : Front s (r+5) b) :
    command g r s (offset r+21)=g.1 ∧ command g r s (offset r+27)=g.2 ∧
    command g r s (endSite (r+5)+3)=b := by
  have a (j : Nat) (l : j<30) : command g r s (offset r+↑j)=(glyph g).testBit j := by
    rw [command,if_pos (by omega),h.ether _ (by unfold offset endSite;omega),
      show (offset r+↑j-offset r).toNat=j by omega]
    simp
  exact ⟨(a 21 (by decide)).trans (labels g).1,(a 27 (by decide)).trans (labels g).2,
    by rw [command,if_neg (by unfold offset endSite;omega),h.face]⟩

theorem Front.nextSlot (g : Command) (h : Front s (r+5) b) :
    Front (run (command g r s) 280) r (next g b) := by
  intro m
  obtain ⟨x,u,v⟩ := h (m+280)
  obtain ⟨y,a,w⟩ := advance g b u
  have z : ∀ i : Int,i≤↑(m+280:Nat) →
      command g r s i=row (train (r+3) (window g b x)) i := by
    intro i l
    rw [window,←applyCommand,command,command,v i l]
  have e := transport r w
  rw [Rotor.trainAdd] at e
  exact ⟨y,a,fun i l => by rw [cone z _ i (by omega),e.eq]⟩

theorem Front.during (g : Command) (h : Front s (r+5) b) :
    ∀ d<280,∀ i : Int,i≤endSite r → run (command g r s) d i=wall d i := by
  obtain ⟨x,u,v⟩ := h (15*r+280)
  obtain ⟨y,a,w⟩ := advance g b u
  have z : ∀ i : Int,i≤↑(15*r+280:Nat) →
      command g r s i=row (train r (train 3 (window g b x))) i := by
    intro i l
    rw [Rotor.trainAdd,window,←applyCommand,command,command,v i l]
  have t : Stable (row (train 3 (window g b x))) := fun _ l => left _ _ l
  intro d l i p
  rw [cone z _ i (by unfold endSite at *;omega),shiftTrain r,moved,shift,
    Duet.Loop.naturalLeft (d:=d) t (fun j w' => w.silent _ (by omega)) _
      (by unfold endSite at *;omega),wall,wall,
    show (i-↑(15*r:Nat))%15=i%15 by omega]

end Rule30.Watched.Control.Seven.Edge.Twist
