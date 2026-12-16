import Rule30.PentaLeverCode

/-! A reusable input on top of the Balance slider. A working sender
keeps the first pair on the clock until launch. It can also refrain
from launch forever, leaving the pair on that clock for all time. -/
namespace Rule30.HiddenTile.Balance.Socket
open Pace Pace.Piece
open Ruler (frame)
set_option Elab.async false

structure Sends (x : Row) (a : Bool) : Prop where
  steady : ∀ t, t<68 ∨ a=false → Strip (frame x t) 0 2 (clock false t%4)
  active : a=true → seam.On (frame x 68) 0

def full (x : Row) (k : Nat) (w : List Bool) : Row := fun i =>
  if i<launch k w.length then raw k w i else x (i-launch k w.length)
def panel (x : Row) (k : Nat) (w : List Bool) : Row := fun i =>
  if i<launch k w.length then board k w i else x (i-launch k w.length)

variable {x : Row} {a : Bool} {k t : Nat} {w : List Bool}

theorem east (x : Row) (k : Nat) (w : List Bool) (t : Nat) :
    ∀ i≥port k w.length, frame (panel x k w) t i=frame (full x k w) t i := by
  apply Ruler.same
  intro i hi
  simp [panel,full,board,show ¬i<port k w.length by omega]

theorem reception (x : Row) (k : Nat) (w : List Bool) (t : Nat) :
    ∀ i : Int, 0≤i →
      frame (full x k w) t (launch k w.length+i)=frame x t i := by
  induction t with
  | zero =>
    intro i hi
    rw [Ruler.origin,Ruler.origin,full,if_neg (by omega),
      show launch k w.length+i-launch k w.length=i by omega]
  | succ t ih =>
    intro i hi
    rw [advance,advance,ih i hi,Int.add_assoc,ih _ (by omega),Int.add_assoc,ih _ (by omega)]

theorem front (x : Row) (k : Nat) (w : List Bool) (t : Nat)
    (i : Int) (hi : 0≤i) :
    run (panel x k w) t (launch k w.length+↑t+i)=frame x t i := by
  rw [show launch k w.length+↑t+i=launch k w.length+i+↑t by omega,←frame,
    east _ _ _ _ _ (by unfold launch;omega),reception _ _ _ _ i hi]

theorem Sends.pair (h : Sends x a) (k : Nat) (w : List Bool) (d : t<68 ∨ a=false) :
    Strip (frame (full x k w) t) (launch k w.length) 2 (clock false t%4) := by
  intro i hi
  have g := h.steady t d i hi
  rw [reception _ _ _ _ _ (by omega),←g,Int.zero_add]

theorem Sends.cold (h : Sends x a) (k : Nat) (w : List Bool) (d : t≤68 ∨ a=false) :
    Cold (frame (full x k w) t) (launch k w.length) t (pieces k w) := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    apply Balance.cold
    intro i hi
    dsimp [full,raw]
    rw [if_pos (by omega),if_pos (by omega),show
      (launch k w.length-↑(width (pieces k w))+↑i-
        (launch k w.length-↑(width (pieces k w)))).toNat=i by omega]
  | succ t ih =>
    exact (ih (d.imp (fun _ => by omega) id)).next (h.pair k w (d.imp (fun _ => by omega) id))

theorem Sends.pulse (h : Sends x a) (k : Nat) (w : List Bool) (e : a=true) :
    Hot (frame (full x k w) 68) (launch k w.length) (pieces k w) := by
  obtain ⟨i,v,s⟩ := h.active e
  refine ⟨(h.cold k w (t:=68) (Or.inl (by decide))).phase_eq (by decide),i,v,?_⟩
  intro q l
  rw [reception _ _ _ _ _ (by omega),←s _ l,Int.zero_add]

theorem Sends.protect (h : Sends x a) {bs extra : List Piece}
    (e : pieces k w=bs++extra) (ht : t<68+ticks bs) :
    ∃ j p rest, Cold (frame (full x k w) t) j p (rest++extra) ∧
      j-↑(width rest)=launch k w.length-↑(width bs) ∧
      launch k w.length-↑(width bs)+↑(68+ticks bs)-102≤j+↑t ∧
      (p+offset rest)%17=(t+offset bs)%17 := by
  have g := west bs
  by_cases b : t≤68 ∨ a=false
  · have c := h.cold k w b
    rw [e] at c
    exact ⟨_,_,bs,c,rfl,by omega,rfl⟩
  have p := h.pulse k w (by simp at b;exact b.2)
  rw [e] at p
  obtain ⟨j,q,r,c,v,y,o⟩ := p.slice (t-68) (by omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega] at c
  exact ⟨j,q,r,c,v,by omega,by omega⟩

theorem Sends.slice (h : Sends x a) (g : a=false ∨ k≤w.count true) (ht : t<time k w.length) :
    ∃ j p rest, Cold (frame (full x k w) t) j p (rest++tail) ∧
      j-↑(width rest)=port k w.length+158 ∧ 56≤j+↑t ∧
      (p+offset rest)%17=t%17 := by
  have l := shape w (17*k)
  have e := (layout k w).1
  have f : offset (line k w)%17=0 := l.2.2
  rcases g with s|s
  · exact ⟨_,_,line k w,h.cold k w (Or.inr s),e,by unfold launch port time;omega,by omega⟩
  have u : time k w.length≤68+ticks (line k w) := by unfold time line;omega
  obtain ⟨j,q,r,c,v,y,o⟩ := h.protect (show pieces k w=line k w++tail by rfl)
    (t:=t) (by omega)
  unfold port at *
  exact ⟨j,q,r,c,by omega,by omega,by omega⟩

end Rule30.HiddenTile.Balance.Socket
