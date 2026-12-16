import Rule30.PentaInputShot

/-! The boundary is specified in laboratory coordinates. A single
high and a 135-cell continuation of the normal lane suffice. After
136 further ticks every site from the original pin east is free. -/
namespace Rule30.Penta.Slant.Difference.Input
open HiddenTile
open HiddenTile.Pace hiding phase
open HiddenTile.Pace.Piece
set_option Elab.async false

/-- r now denotes ordinary physical rows, not moving coordinates. -/
structure Sent (r : Film) (s m : Nat) : Prop where
  aligned : Aligned s m
  prior : ∀ t<s,r t (-7)=beat t
  send : ∀ i<port m+136,r s i=shot m i
  ordinary : ∀ (t : Nat) (i : Int), i<port m ∨ i+↑(t+1)<port m+136 →
    r (s+(t+1)) i=step (r (s+t)) i

def path (r : Film) (s : Nat) : Film :=
  fun t i => r (s+136+t) (i+↑(136+t))

variable {r : Film} {s m t : Nat}

theorem Sent.cone (h : Sent r s m) (u : Nat) (i : Int)
    (b : i+↑u<port m+136) : r (s+u) i=run (shot m) u i := by
  induction u generalizing i with
  | zero => exact h.send i (by omega)
  | succ u ih =>
    rw [h.ordinary u i (.inr b),run,step,step,ih (i-1) (by omega),ih i (by omega),
      ih (i+1) (by omega)]

theorem Sent.free (h : Sent r s m) : Free (path r s) (port m-136) := by
  intro t i b
  rw [path,show s+136+(t+1)=s+(136+t+1) by omega,h.ordinary _ _ (Or.inl (by omega)),
    Ruler.frame,run,run,step,step,path]
  rw [show s+(136+t)=s+136+t by omega,
    show i+↑(136+(t+1))-1=i+↑(1:Nat)-1+↑(136+t) by omega,
    show i+↑(136+(t+1))=i+↑(1:Nat)+↑(136+t) by omega,
    show i+↑(1:Nat)+↑(136+t)+1=i+↑(1:Nat)+1+↑(136+t) by omega]
  rfl

theorem seamBound : ∀ k : Fin seam.count,seam.width k.val≤31 := by decide +kernel

theorem Sent.hot (h : Sent r s m) :
    Hot (path r s 0) (anchor m-78) (track m) := by
  have e : ∀i<port m-136,path r s 0 i=Ruler.frame (shot m) 136 i := by
    intro i a
    exact h.cone 136 (i+136) (by omega)
  obtain ⟨a,k,l,w⟩ := flash m
  have z : seam.width k≤31 := seamBound ⟨k,l⟩
  exact ⟨below a e (by unfold port;omega),k,l,clone w e (by unfold port;omega)⟩

theorem Sent.same (h : Sent r s m) (a : t<date s m) : r t (-7)=beat t := by
  by_cases b : t<s
  · exact h.prior _ b
  by_cases u : t<s+136
  · have p := h.aligned.before (t:=t-s) (by omega)
    rw [←h.cone _ _ (by unfold port anchor;omega),show s+(t-s)=t by omega] at p
    exact p
  unfold date at a
  let d := t-(s+136)
  have l : s+136+d=t := by unfold d;omega
  have g := h.free.untouched (t:=d) (by unfold port;omega) h.hot (by omega)
  rw [path,l,show anchor m-78-10*↑m+5-↑d+↑(136+d)= -7 by unfold anchor;omega] at g
  have z := h.aligned.phase (136+d) (-7-↑(136+d))
  rw [Int.sub_add_cancel,←Nat.add_assoc,l] at z
  rw [g,show beat t=ground t (-7) by rfl,←z,lane,lane,clock,clock,
    show (136+d)%17=d%17 by omega,
    show (-10*↑m+5-↑d:Int)%26=(-7-↑(136+d)-anchor m)%26 by unfold anchor;omega]

theorem Sent.endBit (h : Sent r s m) : r (date s m) (-7)=false := by
  have q := (h.free.travel (by unfold port;omega) h.hot).word 5 (by decide)
  rw [path,show anchor m-78-78*↑m+↑(5:Nat)+↑(136+68*m)= -7 by unfold anchor;omega] at q
  exact q

end Rule30.Penta.Slant.Difference.Input
