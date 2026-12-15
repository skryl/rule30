import Rule30.DoubleTapeReceiverSeal

/-! Three adjacent raw cells drive a selector at the recurrent
receiver. After eleven ticks there are two copies of the selected
bit around a true guard. A zero establishes a permanent screen above
the receiver. All higher material beyond the fixed patch is free. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
open Queue.Flare Ruler
set_option Elab.async false

def select (a b c : Bool) := if b then a else c
def code (a b c : Bool) := 4+8*a.toNat+16*b.toNat+32*c.toNat
def Mux (x : Row) (d : Nat) (a b c : Bool) :=
  Base x (port d+2) 28 ∧ Fits x (port d+2) 17 (code a b c)

def install (upper : Row) (d : Nat) (a b c : Bool) : Row := fun i =>
  if i<port d+2 then Queue.Flare.bit (28+(i-(port d+2))) else
  if i<port d+19 then (code a b c).testBit (i-(port d+2)).toNat else upper i

theorem install.ready (upper : Row) (d : Nat) (a b c : Bool) :
    Mux (install upper d a b c) d a b c := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i hi
  rw [install,if_neg (by omega),if_pos (by omega),
    show (port d+2+i-(port d+2)).toNat=i by omega]

theorem install.upper (upper : Row) (d : Nat) (a b c : Bool) (i : Int)
    (hi : port d+19≤i) : install upper d a b c i=upper i := by
  rw [install,if_neg (by omega),if_neg (by omega)]

theorem install.flip (upper : Row) (d : Nat) (a b c : Bool) (i : Int)
    (ne : i≠port d+6) : install upper d a (!b) c i=install upper d a b c i := by
  have same (a b c : Bool) (i : Fin 17) : i.val≠4 →
      (code a (!b) c).testBit i.val=(code a b c).testBit i.val := by decide +revert +kernel
  rw [install,install]
  split
  · rfl
  split
  · exact same a b c ⟨(i-(port d+2)).toNat,by omega⟩ (by dsimp only;omega)
  rfl

variable {x : Row} {d : Nat} {a b c : Bool}

theorem Mux.input (s : Mux x d a b c) :
    x (port d+5)=a ∧ x (port d+6)=b ∧ x (port d+7)=c := by
  have table (a b c : Bool) :
      (code a b c).testBit 3=a ∧ (code a b c).testBit 4=b ∧ (code a b c).testBit 5=c := by
    decide +revert +kernel
  obtain ⟨u,v,w⟩ := table a b c
  rw [show port d+5=port d+2+↑(3:Nat) by omega,
    show port d+6=port d+2+↑(4:Nat) by omega,show port d+7=port d+2+↑(5:Nat) by omega]
  exact ⟨(s.2 _ (by decide)).trans u,(s.2 _ (by decide)).trans v,(s.2 _ (by decide)).trans w⟩

theorem Mux.ready (s : Mux x d a b c) : Open x d ∧ x (port d)=false := by
  constructor
  · apply opened
    · intro i hi
      rw [s.1 _ (by omega),show 28+(i-(port d+2))=26+(i-port d) by omega]
    rw [s.1 _ (by omega),show 28+(port d+1-(port d+2))=27 by omega];decide
  rw [s.1 _ (by omega),show 28+(port d-(port d+2))=26 by omega];decide

private def seed (a b c : Bool) := 21022 ||| (code a b c <<< 15)
private def view (a b c : Bool) (t : Nat) := evolve (seed a b c) t >>> (11-t)

private theorem initial (s : Mux x d a b c) : Fits x (port d-13) 32 (seed a b c) := by
  have low (i : Fin 15) : Queue.Flare.bit (13+i.val)=(21022:Nat).testBit i.val := by
    decide +revert +kernel
  have h : Fits x (port d-13) 15 21022 := by
    intro i hi
    rw [s.1 _ (by omega),show 28+(port d-13+i-(port d+2))=13+i by omega]
    exact low ⟨i,hi⟩
  exact h.join (n:=17) (by rw [show port d-13+↑(15:Nat)=port d+2 by omega];exact s.2) (by decide)

private theorem window (s : Mux x d a b c) (t n : Nat) (hi : t≤11) (room : t+n≤21) :
    Fits (run x t) (start d) n (view a b c t) := by
  let j := port d-13
  let y : Row := fun i => (seed a b c).testBit (i-j).toNat
  have p : Packed y j (seed a b c) := by
    intro k
    unfold y
    rw [show (j+k-j).toNat=k by omega]
  intro i lt
  have h : frame x t (j+↑(11-t+i:Nat))=frame y t (j+↑(11-t+i:Nat)) := by
    apply light_cone
    intro r lo top
    have e := (initial s (r-j).toNat (by omega)).trans (p (r-j).toNat).symm
    change x (j+↑(r-j).toNat)=_ at e
    rwa [show j+↑(r-j).toNat=r by omega] at e
  rw [view,Nat.testBit_shiftRight,←p.after,←h,frame,
    show j+↑(11-t+i:Nat)+t=start d+i by unfold j port;omega]

theorem Mux.write (s : Mux x d a b c) :
    let y := run x 11
    y (port d)=select a b c ∧ y (port d+1)=true ∧ y (port d+2)=select a b c := by
  have check (a b c : Bool) :
      (view a b c 11).testBit 2=select a b c ∧ (view a b c 11).testBit 3=true ∧
      (view a b c 11).testBit 4=select a b c := by decide +revert +kernel
  obtain ⟨u,v,w⟩ := check a b c
  have h := window s 11 5 (by decide) (by decide)
  dsimp only
  rw [show port d+1=start d+↑(3:Nat) by unfold port;omega,
    show port d+2=start d+↑(4:Nat) by unfold port;omega]
  exact ⟨(h 2 (by decide)).trans u,(h 3 (by decide)).trans v,(h 4 (by decide)).trans w⟩

private def closeAt (a b c : Bool) : Nat :=
  if b then if c then 3 else 2 else if a then 5 else 4

private theorem screened (a b c : Bool) (off : select a b c=false) :
    let t := closeAt a b c
    let w := view a b c t
    t≤5 ∧ (∀ i : Fin 7, w.testBit i.val=Queue.Flare.bit (24+39*t+i.val)) ∧
      (shield ((4+t)%11)).testBit ((w >>> 7) &&& 511)=true := by
  decide +revert +kernel

theorem Mux.low (s : Mux x d a b c) (off : select a b c=false) (k : Nat) :
    raw x d k=false := by
  cases k with
  | zero => exact s.ready.2
  | succ k =>
    obtain ⟨hi,e,v⟩ := screened a b c off
    have f := window s (closeAt a b c) 16 (by omega) (by omega)
    exact (Screen.install s.ready.1 s.ready.2 (by omega) f
      (fun i hi => e ⟨_,hi⟩) v).low _ (by omega)

theorem Mux.onset (s : Mux x d a b c) (on : select a b c=true) :
    Onset x d 1 ∧ Guard (run x (11*1)) d := by
  refine ⟨⟨?_,s.write.1.trans on⟩,.inl s.write.2.1⟩
  intro k hk
  rw [show k=0 by omega]
  exact s.ready.2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
